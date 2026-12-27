"""AI8 changing-activation sessions vs per-token AI6 launch; exact scalar oracle."""
import os
import pathlib
import random
import subprocess
import tempfile
import time

src = pathlib.Path(__file__).with_name("ternary-sparse.rs").resolve()
cpus = sorted(os.sched_getaffinity(0))[:8]
os.sched_setaffinity(0, set(cpus))
workers = len(cpus)
rows = cols = 4096
tokens = 64
print("profile\ttrial\tmode\trequested\twall_ms\tselected_mode\tworkers\tweight_bytes\tcalibration_ms\texecution_ms\tpeak_rss_kib", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d = pathlib.Path(tmp)
    exe = d / "session"
    subprocess.run(["rustc", "--edition=2024", "-C", "opt-level=3", str(src), "-o", str(exe)], check=True)
    for profile, zero in [("random", 33), ("cluster", 90)]:
        subprocess.run([exe, "make", str(rows), str(cols), str(zero), profile, tmp], check=True, stdout=subprocess.DEVNULL)
        dense = (d/"pack5.bin").read_bytes()
        groups = (d/"groups.bin").read_bytes()[cols:]
        # Every token varies with its index; first matches old unpacked generator.
        acts = b"".join(bytes(x ^ ((t*73) & 255) for x in dense[:cols]) for t in range(tokens))
        inputs = {"pack5": acts + dense[cols:], "groups": acts + groups}
        def run(mode, n, data, cap=0):
            start = time.perf_counter_ns()
            p = subprocess.run([exe, "stream-"+mode, str(rows), str(cols), str(tokens), str(n), str(cap)], input=data, capture_output=True, check=True)
            return p, (time.perf_counter_ns()-start)/1e6
        oracle, _ = run("scalar", 1, inputs["pack5"])
        assert oracle.stdout[:rows*4] == (d/"expected.bin").read_bytes()
        assert len(oracle.stdout) == rows*tokens*4
        modes = [("auto", workers, "pack5", 0)]
        for m in ["packed2", "groups"]:
            if subprocess.run([exe, "supported", m]).returncode == 0:
                for n in sorted({1,workers}):
                    for name in [m, "fixed-"+m]:
                        modes.append((name,n,"groups" if m=="groups" else "pack5",0))
        if len(groups) < len(dense)-cols and subprocess.run([exe,"supported","groups"]).returncode==0:
            modes.append(("auto",workers,"pack5",len(groups)))
        rng=random.Random(8)
        for trial in range(1,4):
            rng.shuffle(modes)
            for mode,n,f,cap in modes:
                p,wall=run(mode,n,inputs[f],cap)
                assert p.stdout == oracle.stdout, (profile,mode,n)
                vals=dict(x.split("=") for x in p.stderr.decode().split())
                if cap: assert int(vals["weight_bytes"]) <= cap
                print(f"{profile}\t{trial}\t{mode+('-cap' if cap else '')}\t{n}\t{wall:.3f}\t{vals['selected_mode']}\t{vals['workers']}\t{vals['weight_bytes']}\t{int(vals['calibration_ns'])/1e6:.3f}\t{int(vals['execution_ns'])/1e6:.3f}\t{vals['peak_rss_kib']}",flush=True)
