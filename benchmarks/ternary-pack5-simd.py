"""AI3 research microbenchmark. 2-bit original native AVX2 vs base-3 Rust prototypes.
Same weights, activations, shapes, repetitions and exact outputs; includes I/O.
Experimental SIMD kernels; no BitNet comparison.
"""
import pathlib, subprocess, tempfile, sys, time, statistics
if len(sys.argv)!=2:
    raise SystemExit("usage: python3 benchmarks/ternary-pack5-simd.py /path/to/niyam")
cli=pathlib.Path(sys.argv[1]).resolve(strict=True)
src=pathlib.Path(__file__).with_name("ternary-pack5.rs").resolve()
print("kind\trows\tcols\trepeats\tmode\ttrial\tvalue\tunit",flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=pathlib.Path(tmp)
    exe=d/"pack5"
    subprocess.run(["rustc","--edition=2024","-C","opt-level=3","-C","target-cpu=native",str(src),"-o",str(exe)],check=True)
    for rows,cols in [(1024,4096),(4096,4096),(8192,8192)]:
        reps=16
        subprocess.run([str(exe),"make",str(rows),str(cols),tmp],check=True)
        expected=(d/"expected.bin").read_bytes()
        nsrc=d/"native.nym"
        nsrc.write_text(f"kernel ternary_matvec {rows} {cols} {reps} avx2\n")
        build=subprocess.run([str(cli),"ai-build",str(nsrc),"2048"],cwd=d,check=True,capture_output=True)
        bundle=d/build.stdout.decode().strip()
        subprocess.run([str(cli),"ai-verify",str(bundle),"2048"],cwd=d,check=True,capture_output=True)
        modes={
            "2bit-native-avx2": ([str(bundle/"program")],d/"pack2.bin"),
            "2bit-rust-reference": ([str(cli),"ai-reference",str(nsrc)],d/"pack2.bin"),
            "1.6bit-rust-decode": ([str(exe),"decode",str(rows),str(cols),str(reps)],d/"pack5.bin"),
            "1.6bit-rust-lut": ([str(exe),"lut",str(rows),str(cols),str(reps)],d/"pack5.bin"),
        }
        for mode in ("avx2", "vnni", "vbmi"):
            if subprocess.run([str(exe),"supported",mode]).returncode == 0:
                modes["1.6bit-"+mode]=([str(exe),mode,str(rows),str(cols),str(reps)],d/"pack5.bin")
        for name,(_,file) in modes.items():
            print(f"size\t{rows}\t{cols}\t{reps}\t{name}\t1\t{file.stat().st_size-cols}\tweight_bytes",flush=True)
        measurements={key:[] for key in modes}
        for rep in range(1,4):
            for mode,(cmd,file) in modes.items():
                with file.open("rb") as f:
                    t=time.perf_counter_ns()
                    out=subprocess.run(cmd,stdin=f,capture_output=True,check=True).stdout
                    ms=(time.perf_counter_ns()-t)/1e6
                assert out==expected,(rows,cols,mode)
                measurements[mode].append(ms)
                print(f"time\t{rows}\t{cols}\t{reps}\t{mode}\t{rep}\t{ms:.3f}\tms",flush=True)
        for mode,values in measurements.items():
            med=statistics.median(values)
            print(f"median\t{rows}\t{cols}\t{reps}\t{mode}\t3\t{med:.3f}\tms",flush=True)
            print(f"throughput\t{rows}\t{cols}\t{reps}\t{mode}\t3\t{rows*cols*reps/med/1e6:.3f}\tGterms/s",flush=True)
