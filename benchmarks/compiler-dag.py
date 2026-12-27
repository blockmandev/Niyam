"""E2 source-bound graph/point-proof measurements. Requires pinned Lean."""
import pathlib
import subprocess
import sys
import time

if len(sys.argv) != 2:
    raise SystemExit("usage: python3 benchmarks/compiler-dag.py /path/to/niyam")
root = pathlib.Path(__file__).resolve().parent.parent
cli = str(pathlib.Path(sys.argv[1]).resolve(strict=True))

def run(args):
    begin = time.perf_counter_ns()
    p = subprocess.run([cli, *args], capture_output=True)
    return p, time.perf_counter_ns() - begin

print("fixture\tmode\targs\tstatus\tnodes\tdata_uses\tfault_edges\tlevels\tmax_level_width\tstdout_bytes\twall_ns\tresult", flush=True)
for name in ["compiler_dag", "compiler_dag_closed", "compiler_dag_fault"]:
    source = str(root / "examples" / (name + ".nym"))
    p, ns = run(["dag-check", source])
    assert p.returncode == 0 and b"PASS" in p.stderr, p.stderr
    summary, _, *rows = p.stdout.decode().splitlines()
    fields = dict(item.split("=") for item in summary.split())
    assert len(rows) == int(fields["nodes"])
    print("\t".join([name,"check","-",str(p.returncode),*[fields[k] for k in
        ["nodes","data_uses","fault_edges","levels","max_level_width"]],
        str(len(p.stdout)),str(ns),"checked"]), flush=True)
    cases = {
        "compiler_dag": [(["2","3","true"],"true"),(["2","3","false"],"false"),
                         (["18446744073709551615","3","true"],"E_ARITH")],
        "compiler_dag_closed": [([],"42")],
        "compiler_dag_fault": [(["0"],"E_DIV_ZERO"),(["1"],"E_ARITH")],
    }[name]
    for args, expected in cases:
        p, ns = run(["dag-eval",source,*args])
        if expected.startswith("E_"):
            assert p.returncode != 0 and p.stdout == b"" and expected.encode() in p.stderr, p
        else:
            assert p.returncode == 0 and p.stdout.decode().strip() == expected and b"PASS" in p.stderr,p
        print("\t".join([name,"eval",",".join(args) or "-",str(p.returncode),
            *[fields[k] for k in ["nodes","data_uses","fault_edges","levels","max_level_width"]],
            str(len(p.stdout)),str(ns),expected]),flush=True)
