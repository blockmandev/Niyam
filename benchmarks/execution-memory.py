"""Sample process status directly (Linux) during full no-match scans.

Unlike the wall-time benchmark, this samples /proc/<pid>/status every 5ms;
short-lived peaks can be missed. VmSize includes virtual mappings/reservations,
not physical memory. No allocator tuning or environment changes.
"""
import pathlib
import re
import subprocess
import sys
import time

if sys.platform != "linux" or len(sys.argv) != 2:
    raise SystemExit("usage: python3 benchmarks/execution-memory.py /path/to/niyam")
cli = str(pathlib.Path(sys.argv[1]).resolve(strict=True))
print("items\tworkers\trep\tsamples\tmax_observed_hwm_kib\tmax_observed_vm_kib\tthreads", flush=True)
for count in [10_000_000, 100_000_000, 1_000_000_000]:
    for workers in [1, 4, 8]:
        for rep in range(1, 4):
            p = subprocess.Popen(
                [cli, "stream-square", "1", str(count), "18446744073709551615", str(workers)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            maxima = {"VmHWM:": 0, "VmSize:": 0, "Threads:": 0}
            samples = 0
            while p.poll() is None:
                try:
                    text = pathlib.Path(f"/proc/{p.pid}/status").read_text()
                    found = {}
                    for line in text.splitlines():
                        if not line.strip():
                            continue
                        key, *values = line.split()
                        if key in maxima:
                            found[key] = int(values[0])
                    if len(found) == len(maxima):
                        samples += 1
                        for key, value in found.items():
                            maxima[key] = max(maxima[key], value)
                except (FileNotFoundError, ProcessLookupError):
                    pass
                time.sleep(0.005)
            out, err = p.communicate()
            assert p.returncode == 0 and out == b"none\n"
            assert int(re.search(rb"tested=(\d+)", err).group(1)) == count
            assert samples > 0 and maxima["VmHWM:"] > 0
            print(f"{count}\t{workers}\t{rep}\t{samples}\t{maxima['VmHWM:']}\t{maxima['VmSize:']}\t{maxima['Threads:']}", flush=True)
