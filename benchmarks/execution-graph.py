"""Reproduce host DAG and deterministic stream experiments (Linux, Python stdlib).

Usage: python3 benchmarks/execution-graph.py target/release/niyam
Each row is one measured process. wait4 peak RSS includes launch overhead;
it is not a proof or a direct measurement of the worker-state allocation.
"""
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

if sys.platform != "linux" or len(sys.argv) != 2:
    raise SystemExit("usage (Linux): python3 benchmarks/execution-graph.py /path/to/niyam")
cli = str(pathlib.Path(sys.argv[1]).resolve(strict=True))

def run(args):
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter_ns()
        proc = subprocess.Popen([cli, *args], stdout=out, stderr=err)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - start
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read(), err.read()
        assert proc.returncode == 0, (args, stderr)
        return stdout, stderr, elapsed, usage.ru_maxrss

print("case\titems\tworkers\trep\ttested\twall_ns\tpeak_rss_kib\tresult", flush=True)
# Full scans: positive squares up to 10^18 cannot be divisible by U64_MAX.
# Fixed worker count; compare one million with one billion actual tests.
for count in [1_000_000, 10_000_000, 100_000_000, 1_000_000_000]:
    for workers in [1, 4, 8]:
        for rep in range(1, 4):
            out, err, ns, rss = run(["stream-square", "1", str(count), "18446744073709551615", str(workers)])
            assert out == b"none\n"
            tested = int(re.search(rb"tested=(\d+)", err).group(1))
            assert tested == count, (count, err)
            print(f"full_scan\t{count}\t{workers}\t{rep}\t{tested}\t{ns}\t{rss}\tnone", flush=True)
# Original search: identical deterministic result, but candidate counts can
# differ with scheduling. Symbolic route is a special-case optimization.
for mode in ["1", "4", "8", "symbolic"]:
    for rep in range(1, 4):
        out, err, ns, rss = run(["stream-square", "1", "1000000000", "9999", mode])
        assert out == b"11108889\n"
        tested = int(re.search(rb"tested=(\d+)", err).group(1))
        print(f"first_match\t1000000000\t{mode}\t{rep}\t{tested}\t{ns}\t{rss}\t11108889", flush=True)
# Sequential DAG computation with checked sum, not parallel DAG scheduling.
with tempfile.TemporaryDirectory() as d:
    graph = pathlib.Path(d) / "chain.nydag"
    for count in [1000, 10000, 100000]:
        with graph.open("w") as f:
            f.write(f"nodes {count}\n")
            for i in range(count):
                f.write(f"node {i} 1\n")
            for i in range(count - 1):
                f.write(f"edge {i} {i+1}\n")
        for rep in range(1, 4):
            out, _, ns, rss = run(["dag-run", str(graph)])
            rows = out.splitlines()
            assert len(rows) == count
            assert all(row == f"{i}\t{i}\t{i+1}".encode() for i, row in enumerate(rows))
            print(f"dag_chain\t{count}\t1\t{rep}\t{count}\t{ns}\t{rss}\t{count}", flush=True)
