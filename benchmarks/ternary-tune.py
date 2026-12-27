"""AI7 cold-launch comparison: exact independent reference, including tuning."""
import os
import pathlib
import random
import subprocess
import tempfile
import time

src = pathlib.Path(__file__).with_name("ternary-sparse.rs").resolve()
rows = cols = 4096
reps = 32
workers = min(8, len(os.sched_getaffinity(0)))
os.sched_setaffinity(0, set(sorted(os.sched_getaffinity(0))[:workers]))
print("profile\ttrial\tmode\tworkers\twall_ms\tselected_mode\tselected_workers\tweight_bytes\tcalibration_ms\tconversion_ms\texecution_ms", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d = pathlib.Path(tmp)
    exe = d / "tune"
    # Generic target: feature detection, not host-dependent compilation.
    subprocess.run(["rustc", "--edition=2024", "-C", "opt-level=3", str(src), "-o", str(exe)], check=True)
    for profile, zero in [("random", 33), ("cluster", 90)]:
        subprocess.run([exe, "make", str(rows), str(cols), str(zero), profile, tmp], check=True, stdout=subprocess.DEVNULL)
        expected = (d / "expected.bin").read_bytes()
        group_bytes = (d / "groups.bin").stat().st_size - cols
        dense_bytes = (d / "pack5.bin").stat().st_size - cols
        modes = [("tune", workers, "pack5", 0)]
        for m in ["avx2", "vnni", "vbmi", "packed1", "packed2", "packed4", "groups"]:
            if subprocess.run([exe, "supported", m]).returncode == 0:
                for n in sorted({1, workers}):
                    modes.append(("parallel-" + m, n, "groups" if m == "groups" else "pack5", 0))
        if group_bytes < dense_bytes and subprocess.run([exe, "supported", "groups"]).returncode == 0:
            modes.append(("tune", workers, "pack5", group_bytes))
        rng = random.Random(7)
        for trial in range(1, 4):
            rng.shuffle(modes)
            for mode, n, f, cap in modes:
                with (d / (f + ".bin")).open("rb") as data:
                    start = time.perf_counter_ns()
                    p = subprocess.run([exe, mode, str(rows), str(cols), str(reps), str(n), str(cap)], stdin=data, capture_output=True, check=True)
                    ms = (time.perf_counter_ns() - start) / 1e6
                assert p.stdout == expected, (profile, mode, n, cap)
                if mode == "tune":
                    vals = dict(x.split("=") for x in p.stderr.decode().split())
                    if cap:
                        assert int(vals["selected_bytes"]) <= cap
                    print(f"{profile}\t{trial}\t{mode}{'-cap' if cap else ''}\t{n}\t{ms:.3f}\t{vals['selected_mode']}\t{vals['workers']}\t{vals['selected_bytes']}\t" + "\t".join(f"{int(vals[k])/1e6:.3f}" for k in ["calibration_ns", "conversion_ns", "execution_ns"]), flush=True)
                else:
                    print(f"{profile}\t{trial}\t{mode}\t{n}\t{ms:.3f}\t{mode[9:]}\t{n}\t{group_bytes if f == 'groups' else dense_bytes}\t-\t-\t-", flush=True)
