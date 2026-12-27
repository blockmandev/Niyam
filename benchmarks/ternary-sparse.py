"""AI5 exact sparse benchmark. Linux x86-64, same synthetic inputs for all modes."""
import os, pathlib, random, statistics, subprocess, sys, tempfile, time
if len(sys.argv)!=2:
    raise SystemExit("usage: python3 benchmarks/ternary-sparse.py /path/to/niyam")
cli=pathlib.Path(sys.argv[1]).resolve(strict=True)
cpu=min(os.sched_getaffinity(0)); os.sched_setaffinity(0,{cpu})
print(f"pinned CPU {cpu}",file=sys.stderr)
src=pathlib.Path(__file__).with_suffix(".rs").resolve()
rows=cols=4096; reps=16
print("kind\tprofile\tzero_target\tactual_zero_pct\trows\tcols\trepeats\tmode\ttrial\tvalue\tunit",flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=pathlib.Path(tmp); exe=d/"sparse"
    subprocess.run(["rustc","--edition=2024","-C","opt-level=3","-C","target-cpu=native",str(src),"-o",str(exe)],check=True)
    nsrc=d/"native.nym";nsrc.write_text(f"kernel ternary_matvec {rows} {cols} {reps} avx2\n")
    build=subprocess.run([str(cli),"ai-build",str(nsrc),"2048"],cwd=d,check=True,capture_output=True)
    bundle=d/build.stdout.decode().strip()
    subprocess.run([str(cli),"ai-verify",str(bundle),"2048"],cwd=d,check=True,capture_output=True)
    for profile,zero in [("random",33),("random",50),("random",70),("random",90),("random",99),("cluster",90)]:
        nz=int(subprocess.check_output([str(exe),"make",str(rows),str(cols),str(zero),profile,tmp]))
        actual=100*(1-nz/(rows*cols)); prefix=f"{profile}\t{zero}\t{actual:.4f}\t{rows}\t{cols}\t{reps}"
        expected=(d/"expected.bin").read_bytes()
        modes={"2bit-native":([str(bundle/"program")],d/"pack2.bin")}
        for mode,file in [("packed1","pack5"),("groups","groups"),("signs","signs")]:
            if subprocess.run([str(exe),"supported",mode]).returncode==0:
                modes[mode]=([str(exe),mode,str(rows),str(cols),str(reps)],d/(file+".bin"))
        for mode,(_,file) in modes.items():
            print(f"size\t{prefix}\t{mode}\t1\t{file.stat().st_size-cols}\tweight_bytes",flush=True)
        rng=random.Random(9243); measured={m:[] for m in modes}
        for trial in range(1,6):
            order=list(modes);rng.shuffle(order)
            for mode in order:
                cmd,file=modes[mode]
                with file.open("rb") as f:
                    t=time.perf_counter_ns(); out=subprocess.run(cmd,stdin=f,capture_output=True,check=True).stdout; elapsed=(time.perf_counter_ns()-t)/1e6
                assert out==expected,(profile,zero,mode)
                measured[mode].append(elapsed)
                print(f"time\t{prefix}\t{mode}\t{trial}\t{elapsed:.3f}\tms",flush=True)
        for mode,values in measured.items():
            print(f"median\t{prefix}\t{mode}\t5\t{statistics.median(values):.3f}\tms",flush=True)
