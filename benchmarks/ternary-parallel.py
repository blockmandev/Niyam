"""AI6 specialized row-shard benchmark; same input on all thread counts."""
import os, pathlib, random, statistics, subprocess, tempfile, time
src=pathlib.Path(__file__).with_name("ternary-sparse.rs").resolve()
cpus=sorted(os.sched_getaffinity(0))
counts=[n for n in (1,2,4,8) if n<=len(cpus)]
print(f"allowed logical CPUs {cpus}",file=__import__("sys").stderr)
rows=cols=8192; reps=64
print("kind\tprofile\tzero_target\tactual_zero_pct\trows\tcols\trepeats\tmode\tworkers\ttrial\tvalue\tunit",flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=pathlib.Path(tmp);exe=d/"parallel"
    subprocess.run(["rustc","--edition=2024","-C","opt-level=3","-C","target-cpu=native",str(src),"-o",str(exe)],check=True)
    for profile,zero in [("random",33),("cluster",90)]:
        nz=int(subprocess.check_output([str(exe),"make",str(rows),str(cols),str(zero),profile,tmp]))
        prefix=f"{profile}\t{zero}\t{100*(1-nz/(rows*cols)):.4f}\t{rows}\t{cols}\t{reps}"
        expected=(d/"expected.bin").read_bytes()
        modes={"packed1":"pack5","groups":"groups"}
        modes={m:f for m,f in modes.items() if subprocess.run([str(exe),"supported",m]).returncode==0}
        if not modes: raise SystemExit("host lacks benchmark SIMD features")
        keys=[(m,n) for m in modes for n in counts]
        measurements={key:[] for key in keys}; memories={key:[] for key in keys}
        rng=random.Random(5278)
        for trial in range(1,6):
            order=keys.copy();rng.shuffle(order)
            for mode,n in order:
                file=d/(modes[mode]+".bin")
                cmd=[str(exe),"parallel-"+mode,str(rows),str(cols),str(reps),str(n)]
                mask=set(cpus[:n])
                with file.open("rb") as f:
                    start=time.perf_counter_ns()
                    result=subprocess.run(cmd,stdin=f,capture_output=True,check=True,preexec_fn=lambda:os.sched_setaffinity(0,mask))
                    ms=(time.perf_counter_ns()-start)/1e6
                assert result.stdout==expected,(profile,mode,n)
                rss=int(result.stderr.decode().split("peak_rss_kib=")[-1].strip())
                measurements[mode,n].append(ms);memories[mode,n].append(rss)
                print(f"time\t{prefix}\t{mode}\t{n}\t{trial}\t{ms:.3f}\tms",flush=True)
                print(f"rss\t{prefix}\t{mode}\t{n}\t{trial}\t{rss}\tKiB",flush=True)
        for mode,n in keys:
            med=statistics.median(measurements[mode,n])
            print(f"median\t{prefix}\t{mode}\t{n}\t5\t{med:.3f}\tms",flush=True)
            print(f"rss_median\t{prefix}\t{mode}\t{n}\t5\t{statistics.median(memories[mode,n]):.0f}\tKiB",flush=True)
            print(f"weight_bytes\t{prefix}\t{mode}\t{n}\t5\t{(d/(modes[mode]+'.bin')).stat().st_size-cols}\tbytes",flush=True)
            print(f"speedup\t{prefix}\t{mode}\t{n}\t5\t{statistics.median(measurements[mode,1])/med:.3f}\tx",flush=True)
