"""AI10 synthetic checkpoint scoring and generation, not trained-model performance."""
import math
import os
import pathlib
import struct
import subprocess
import tempfile
import time

src=pathlib.Path(__file__).with_name("ternary-transformer.rs").resolve()
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
print("dim\tlayers\tcontext\ttrial\tcache\tmode\tselected\twall_ms\texecution_ms\tcheckpoint_bytes\tweight_bytes\tkv_bytes\tscratch_bytes\trss_kib\tmax_abs_vs_f32\trmse_vs_f32\ttop1_agreement",flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=pathlib.Path(tmp);exe=d/"model";file=d/"fixture.nymmdl"
    subprocess.run(["rustc","--edition=2024","-C","opt-level=3","-D","warnings",str(src),"-o",str(exe)],check=True)
    def call(cmd,mode,cache,*args):
        start=time.perf_counter_ns()
        p=subprocess.run([exe,"model",cmd,file,mode,cache,*map(str,args)],capture_output=True,check=True)
        return p,(time.perf_counter_ns()-start)/1e6,dict(x.split("=") for x in p.stderr.decode().split())
    for width,layers,ctx in [(128,4,64),(512,4,128),(1024,4,64)]:
        subprocess.run([exe,"model","make",file,str(width),str(ctx),str(layers)],check=True,capture_output=True)
        expected={}
        for cache in ["f32","i8"]:
            p,_,_=call("score","scalar",cache,ctx)
            assert len(p.stdout)==ctx*258*4
            expected[cache]=p.stdout
        ref=struct.unpack("<"+"f"*(len(expected["f32"])//4),expected["f32"])
        for trial in range(1,4):
            modes=[("scalar","f32"),("auto","i8"),("auto","f32"),("scalar","i8")]
            if trial%2==0:modes.reverse()
            for mode,cache in modes:
                p,wall,vals=call("score",mode,cache,ctx)
                assert p.stdout==expected[cache],(width,mode,cache)
                got=struct.unpack("<"+"f"*(len(p.stdout)//4),p.stdout)
                assert all(math.isfinite(x) for x in got)
                diff=[abs(a-b) for a,b in zip(ref,got)]
                agree=sum(max((j for j in range(258) if j!=256),key=lambda j:ref[i+j])==max((j for j in range(258) if j!=256),key=lambda j:got[i+j]) for i in range(0,len(ref),258))
                print(f"{width}\t{layers}\t{ctx}\t{trial}\t{cache}\t{mode}\t{vals['mode']}\t{wall:.3f}\t{int(vals['execution_ns'])/1e6:.3f}\t{file.stat().st_size}\t{vals['weight_bytes']}\t{vals['kv_bytes']}\t{vals['scratch_bytes']}\t{vals['peak_rss_kib']}\t{max(diff):.9g}\t{math.sqrt(sum(x*x for x in diff)/len(diff)):.9g}\t{agree}/{ctx}",flush=True)
    # Separate greedy generation validation; raw bytes may be non-UTF-8.
    subprocess.run([exe,"model","make",file,"128","64","4"],check=True,capture_output=True)
    for cache in ["f32","i8"]:
        a,_,_=call("generate","scalar",cache,"Niyam",32)
        b,_,v=call("generate","auto",cache,"Niyam",32)
        assert a.stdout==b.stdout and len(a.stdout)>0
        print(f"generation {cache}: {len(b.stdout)} bytes, scalar/auto identical; hex={b.stdout.hex()}",file=__import__("sys").stderr)
