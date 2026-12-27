"""AI9 synthetic decoder-block comparison (not full-model token/s)."""
import csv
import math
import os
import pathlib
import statistics
import struct
import subprocess
import tempfile
import time

src = pathlib.Path(__file__).with_name("ternary-transformer.rs").resolve()
if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
print("dim\tcontext\ttrial\tmode\tselected\twall_ms\texecution_ms\tweight_bytes\tkv_bytes\tscratch_bytes\tpeak_rss_kib\tmax_abs_error", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    exe = pathlib.Path(tmp) / "block"
    subprocess.run(["rustc", "--edition=2024", "-C", "opt-level=3", "-D", "warnings", str(src), "-o", str(exe)], check=True)
    def run(mode, d, ctx):
        start = time.perf_counter_ns()
        p = subprocess.run([exe, mode, str(d), str(ctx)], capture_output=True, check=True)
        wall = (time.perf_counter_ns() - start)/1e6
        assert len(p.stdout) == d*ctx*4
        return p, wall
    def compare(data, ref):
        a = struct.unpack("<"+"f"*(len(data)//4), data)
        b = struct.unpack("<"+"f"*(len(ref)//4), ref)
        assert all(math.isfinite(x) for x in a)
        return max(abs(x-y) for x,y in zip(a,b))
    for d,ctx in [(64,16),(128,32),(512,128),(1024,128)]:
        # At small sizes compare against the independent unpacked no-cache
        # oracle. Larger shapes use the exact packed scalar block as oracle.
        oracle,_=run("reference" if d<=128 else "scalar", d, ctx)
        for trial in range(1,6):
            for mode in (["scalar","auto"] if trial%2 else ["auto","scalar"]):
                p,wall=run(mode,d,ctx)
                err=compare(p.stdout,oracle.stdout)
                assert err<=1e-5,(d,ctx,mode,err)
                vals=dict(x.split("=") for x in p.stderr.decode().split())
                print(f"{d}\t{ctx}\t{trial}\t{mode}\t{vals['mode']}\t{wall:.3f}\t{int(vals['execution_ns'])/1e6:.3f}\t{vals['weight_bytes']}\t{vals['kv_bytes']}\t{vals['scratch_bytes']}\t{vals['peak_rss_kib']}\t{err:.9g}",flush=True)
