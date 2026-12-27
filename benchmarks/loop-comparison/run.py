#!/usr/bin/env python3
"""Measure sustained conditional recurrence on Linux x86-64."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics as stats
import subprocess as sp
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
START = HERE.parent / "runtime-comparison/start.S"
COUNTS = (0, 1_000_000, 10_000_000)
SEED = 7901


def write_tsv(p, header, rows):
    with p.open("w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def reference(n):
    x = 7
    for _ in range(n):
        x = x + 7919 if x < 50000 else x - 40009
    return f"{x}\n".encode()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--zig", default="zig")
    ap.add_argument("--samples", type=int, default=25)
    ap.add_argument("--cpu", type=int)
    ap.add_argument("--revision", required=True)
    a = ap.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64" or a.samples < 10:
        ap.error("Linux x86-64, at least ten samples required")
    if a.cpu is not None:
        os.sched_setaffinity(0, {a.cpu})
    if not os.environ.get("NIYAM_LEAN"):
        ap.error("set NIYAM_LEAN to Lean 4.19.0")
    versions = {k: sp.check_output(v, text=True).splitlines()[0] for k,v in {
        "rust":["rustc","--version"], "lean":[os.environ["NIYAM_LEAN"],"--version"],
        "gcc":["gcc","--version"], "zig":[a.zig,"version"], "ld":["ld","--version"]}.items()}
    if not versions["rust"].startswith("rustc 1.101.0") or versions["zig"] != "0.15.2":
        ap.error("requires pinned Rust 1.101.0 and Zig 0.15.2")
    a.out.mkdir(parents=True, exist_ok=True)
    out = a.out.resolve()
    commands = []
    def cmd(args, cwd):
        args = list(map(str,args))
        commands.append({"argv":args,"cwd":str(cwd)})
        print("+", *args, flush=True)
        return sp.check_output(args,cwd=cwd,text=True).strip()
    with tempfile.TemporaryDirectory(prefix="niyam-m79-") as tmp:
        d = Path(tmp)
        cmd(["cargo","build","--release","--locked","-p","niyam-cli"],ROOT)
        cli=Path(json.loads(cmd(["cargo","metadata","--format-version","1","--no-deps"],ROOT))["target_directory"])/"release/niyam"
        b = d / cmd([cli,"build-input-loop",ROOT/"examples/input_loop.nym",512],d)
        cmd([cli,"verify-input-loop",b,512],d)
        paths={"niyam":b/"program"}
        free=["-DFREESTANDING","-ffreestanding","-fno-builtin","-fno-stack-protector",
              "-nostdlib","-static","-no-pie","-Wl,-z,noexecstack"]
        cflags=["-s","-Wl,--build-id=none"]
        rf=["--edition=2024","-C","panic=abort","-C","codegen-units=1"]
        for opt in ("size","speed"):
            copt="-Os" if opt=="size" else "-O3"
            ropt="z" if opt=="size" else "3"
            zopt="ReleaseSmall" if opt=="size" else "ReleaseFast"
            cc=d/f"c-free-{opt}"
            cmd(["gcc",copt,*cflags,*free,HERE/"baseline.c",START,"-o",cc],d)
            paths[cc.name]=cc
            r=d/f"rust-std-{opt}"
            cmd(["rustc",HERE/"std.rs",*rf,"-C",f"opt-level={ropt}","-C","lto=fat","-C","strip=symbols","-o",r],d)
            paths[r.name]=r
            k=d/f"kernel-{opt}.o"
            cmd(["rustc",HERE/"kernel.rs",*rf,"-C",f"opt-level={ropt}","-C","link-dead-code","--crate-type=lib","--emit=obj","-o",k],d)
            symbols=[l.split()[-1] for l in cmd(["nm","--defined-only",k],d).splitlines() if " T " in l and "kernel" in l]
            if len(symbols)!=1:
                raise RuntimeError("expected a single kernel symbol")
            r=d/f"rust-no-std+C-{opt}"
            cmd(["gcc",copt,*cflags,*free,f'-DRUST_KERNEL="{symbols[0]}"',HERE/"baseline.c",START,k,"-o",r],d)
            paths[r.name]=r
            z=d/f"zig-{opt}"
            cmd([a.zig,"build-exe",HERE/"main.zig","-O",zopt,"-fstrip","-target","x86_64-linux",f"-femit-bin={z}"],d)
            paths[z.name]=z
        good={n:reference(n) for n in (0,1,2,6,7,8,100,12345,*COUNTS)}
        bad=[[],[""],["-1"],["10000001"],["18446744073709551616"],["0"*21],["1","2"],["1x"],[" 1"]]
        for p in paths.values():
            for n,y in good.items():
                r=sp.run([p,str(n)],capture_output=True,timeout=10)
                assert (r.returncode,r.stdout,r.stderr)==(0,y,b""),(p,n,r)
            for args in bad:
                r=sp.run([p,*args],capture_output=True,timeout=10)
                assert (r.returncode,r.stdout,r.stderr)==(2,b"",b""),(p,args,r)
            with open("/dev/full","wb") as f:
                r=sp.run([p,"1"],stdout=f,stderr=sp.PIPE,timeout=10)
            assert (r.returncode,r.stderr)==(1,b""),(p,r)
        print(f"PASS: {len(paths)} profiles x {len(good)+len(bad)+1} checks",flush=True)
        rng=random.Random(SEED)
        cases=[(name,n) for name in paths for n in COUNTS]
        raw=[]
        for i in range(-3,a.samples):
            rng.shuffle(cases)
            for name,n in cases:
                start=time.perf_counter_ns()
                r=sp.run([paths[name],str(n)],capture_output=True,timeout=10)
                ns=time.perf_counter_ns()-start
                assert (r.returncode,r.stdout,r.stderr)==(0,good[n],b""),(name,n,r)
                if i>=0:
                    raw.append((i,name,n,ns))
        write_tsv(out/"samples.tsv",["round","profile","iterations","elapsed_ns"],raw)
        summary=[]
        for name,p in paths.items():
            medians=[]
            for n in COUNTS:
                vals=sorted(row[3] for row in raw if row[1:3]==(name,n))
                medians.append(stats.median(vals))
                summary.append([name,n,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest(),
                                len(vals),round(stats.median(vals)/1e6,6),
                                round(vals[math.ceil(.95*len(vals))-1]/1e6,6),""])
            # Slope between two large input sizes reduces fixed startup cost;
            # includes loop control, not a CPU instruction throughput claim.
            summary[-1][-1]=round((medians[2]-medians[1])/(COUNTS[2]-COUNTS[1]),6)
        write_tsv(out/"summary.tsv",["profile","iterations","exe_bytes","sha256","samples","p50_ms","p95_ms","slope_ns_per_iteration"],summary)
        cpu=next((l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name")),"unknown")
        (out/"environment.json").write_text(json.dumps({"compiler_revision":a.revision,"cpu":cpu,
            "platform":platform.platform(),"cpu_affinity":sorted(os.sched_getaffinity(0)),"versions":versions,
            "seed":SEED,"warmups":3,"samples_each":a.samples,"commands":commands,
            "source_sha256":hashlib.sha256((ROOT/"examples/input_loop.nym").read_bytes()).hexdigest(),
            "proof_bundle_bytes":sum(f.stat().st_size for f in b.rglob("*") if f.is_file()),
            "expected_outputs":{n: y.decode().strip() for n,y in good.items()}},indent=2)+"\n")
        print(f"PASS: {len(raw)} timed runs",flush=True)


if __name__=="__main__":
    main()
