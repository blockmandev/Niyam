"""AI1 exact packed ternary matrix-vector synthetic CPU comparison.
Same inputs, same 16 repeated evaluations, same output for all paths.
Timing is launch-to-exit, includes data I/O, validation and allocation.
No model, tokenizer, KV cache or bitnet.cpp/llama.cpp is benchmarked.
"""
import hashlib
import pathlib
import random
import statistics
import subprocess
import sys
import tempfile
import time

if sys.platform != "linux" or len(sys.argv) != 2:
    raise SystemExit("usage: python3 benchmarks/ternary-matvec.py /path/to/niyam")
cli = str(pathlib.Path(sys.argv[1]).resolve(strict=True))
flags = pathlib.Path("/proc/cpuinfo").read_text().splitlines()
if not any(line.startswith("flags") and "avx2" in line.split() for line in flags):
    raise SystemExit("this comparison requires AVX2")
print("kind\trows\tcols\trepeats\timplementation\ttrial\tvalue\tunit\tdetail", flush=True)
# Deterministic synthetic two-bit codes: map the reserved 3 to 1 (zero).
translation = bytes(sum((1 if ((b >> (2*p)) & 3) == 3 else ((b >> (2*p)) & 3)) << (2*p)
                        for p in range(4)) for b in range(256))
with tempfile.TemporaryDirectory() as tmp:
    cwd = pathlib.Path(tmp)
    for rows, cols in [(1024,4096),(4096,4096),(8192,8192)]:
        repeats = 16
        rng = random.Random(20261227 + rows + cols)
        inp = cwd / "input"
        inp.write_bytes(rng.randbytes(cols) + rng.randbytes(rows*cols//4).translate(translation))
        commands = {}
        for mode in ("scalar","avx2","auto"):
            source = cwd / (mode+".nym")
            source.write_text(f"kernel ternary_matvec {rows} {cols} {repeats} {mode}\n")
            b = subprocess.run([cli,"ai-build",str(source),"2048"],cwd=cwd,check=True,capture_output=True)
            bundle = cwd / b.stdout.decode().strip()
            subprocess.run([cli,"ai-verify",str(bundle),"2048"],cwd=cwd,check=True,capture_output=True)
            exe = bundle/"program"
            print(f"size\t{rows}\t{cols}\t{repeats}\t{mode}\t1\t{exe.stat().st_size}\tbytes\tverified ELF",flush=True)
            commands[mode] = [str(exe)]
        commands["rust-reference"] = [cli,"ai-reference",str(cwd/"scalar.nym")]
        with inp.open("rb") as f:
            expected = subprocess.run(commands["rust-reference"],stdin=f,check=True,capture_output=True).stdout
        assert len(expected) == rows*4
        with inp.open("rb") as f:
            auto = subprocess.run(commands["auto"],stdin=f,check=True,capture_output=True).stdout
        assert auto == expected
        print(f"match\t{rows}\t{cols}\t{repeats}\tauto\t1\t{hashlib.sha256(expected).hexdigest()}\tsha256\tfull vector agrees",flush=True)
        del commands["auto"]
        samples = {k:[] for k in commands}
        for trial in range(1,4):
            for mode,command in commands.items():
                with inp.open("rb") as f:
                    start = time.perf_counter_ns()
                    result = subprocess.run(command,stdin=f,check=True,capture_output=True)
                    ms = (time.perf_counter_ns()-start)/1e6
                assert result.stdout == expected
                samples[mode].append(ms)
                print(f"time\t{rows}\t{cols}\t{repeats}\t{mode}\t{trial}\t{ms:.3f}\tms\tlaunch-to-exit",flush=True)
        for mode, values in samples.items():
            median=statistics.median(values)
            print(f"median\t{rows}\t{cols}\t{repeats}\t{mode}\t3\t{median:.3f}\tms\tthree trials",flush=True)
            print(f"throughput\t{rows}\t{cols}\t{repeats}\t{mode}\t3\t{rows*cols*repeats/median/1e6:.3f}\tGterms/s\tternary dot terms not tokens",flush=True)
        # One separately sampled run per implementation. Output file avoids
        # pipe-size deadlock when sampling a large vector.
        for mode,command in commands.items():
            maxima={"VmHWM:":0,"VmSize:":0}
            count=0
            with inp.open("rb") as f, tempfile.TemporaryFile() as out:
                with subprocess.Popen(command,stdin=f,stdout=out,stderr=subprocess.DEVNULL) as proc:
                    while proc.poll() is None:
                        try:
                            found={}
                            for line in pathlib.Path(f"/proc/{proc.pid}/status").read_text().splitlines():
                                key,*values=line.split()
                                if key in maxima:
                                    found[key]=int(values[0])
                            if found.keys()==maxima.keys():
                                count+=1
                                for key,value in found.items(): maxima[key]=max(maxima[key],value)
                        except (FileNotFoundError,ProcessLookupError):
                            pass
                        time.sleep(.001)
                    assert proc.returncode==0
                out.seek(0)
                assert out.read()==expected
            assert count>0
            for key,value in maxima.items():
                print(f"{key[:-1]}\t{rows}\t{cols}\t{repeats}\t{mode}\t1\t{value}\tKiB\t{count} samples; 1ms interval",flush=True)
