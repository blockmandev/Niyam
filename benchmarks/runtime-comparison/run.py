#!/usr/bin/env python3
"""M7.8: checked U64 programs, Linux x86-64. No latency thresholds in CI."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORKLOADS = {"add": (1, "input_add"), "square": (2, "input_square"),
             "affine": (3, "input_affine")}
PROFILES = ("niyam", "rust-std", "rust-no-std+C-entry", "c-libc",
            "c-freestanding", "zig")
MAX = 2**64 - 1
SEED = 7801


def expected(workload, args):
    if len(args) != 1:
        return 2, b""
    s = args[0]
    if not 1 <= len(s) <= 20 or not all(48 <= c <= 57 for c in s):
        return 2, b""
    x = int(s)
    if x > MAX:
        return 2, b""
    if workload == "add" and x < MAX:
        y = x + 1
    elif workload == "square" and x <= 2**32 - 1:
        y = x*x
    elif workload == "affine" and 10 <= x <= 100:
        y = (x-10)*2
    else:
        return 2, b""
    return 0, f"{y}\n".encode()


def run_cmd(cmd, cwd, commands):
    cmd = [str(i) for i in cmd]
    commands.append({"cwd": str(cwd), "argv": cmd})
    print("+", shlex.join(cmd), flush=True)
    start = time.perf_counter_ns()
    result = subprocess.run(cmd, cwd=cwd, check=True, stdout=subprocess.PIPE)
    return result.stdout.decode().strip(), (time.perf_counter_ns()-start)/1e6


def build_all(work, commands, zig):
    _, setup_ms = run_cmd(["cargo", "build", "--release", "--locked", "-p", "niyam-cli"], ROOT, commands)
    metadata, _ = run_cmd(["cargo", "metadata", "--format-version", "1", "--no-deps"], ROOT, commands)
    cli = Path(json.loads(metadata)["target_directory"]) / "release/niyam"
    paths, records = {}, []
    for name, (number, fixture) in WORKLOADS.items():
        d = work / name
        d.mkdir()
        source = ROOT / "examples" / (fixture + ".nym")
        bundle_name, build_ms = run_cmd([cli, "build-input-compact", source, 512], d, commands)
        bundle = d / bundle_name
        _, verify_ms = run_cmd([cli, "verify-input-compact", bundle, 512], d, commands)
        p = bundle / "program"
        paths[name, "niyam"] = p
        records.append((name, "niyam", p, build_ms, verify_ms,
                        sum(f.stat().st_size for f in bundle.rglob("*") if f.is_file())))
        flags = ["-Os", "-s", f"-DWORKLOAD={number}", "-Wl,--build-id=none"]
        freestanding = ["-DFREESTANDING", "-ffreestanding", "-fno-builtin",
                        "-fno-stack-protector", "-nostdlib", "-static", "-no-pie",
                        "-Wl,-z,noexecstack"]
        rflags = ["--edition=2024", "--cfg", name, "-C", "opt-level=z",
                  "-C", "panic=abort", "-C", "codegen-units=1"]
        for profile in PROFILES[1:]:
            p = d / profile
            if profile == "rust-std":
                cmd = ["rustc", HERE/"std.rs", *rflags, "-C", "lto=fat",
                       "-C", "strip=symbols", "-o", p]
            elif profile == "rust-no-std+C-entry":
                obj = d/"kernel.o"
                _, k_ms = run_cmd(["rustc", HERE/"kernel.rs", *rflags,
                                  "-C", "link-dead-code", "--crate-type=lib", "--emit=obj", "-o", obj], d, commands)
                syms, _ = run_cmd(["nm", "--defined-only", obj], d, commands)
                symbols = [line.split()[-1] for line in syms.splitlines()
                           if " T " in line and "kernel" in line]
                if len(symbols) != 1:
                    raise ValueError("expected exactly one Rust kernel ABI symbol")
                cmd = ["gcc", *flags, *freestanding, f'-DRUST_KERNEL="{symbols[0]}"',
                       HERE/"baseline.c", HERE/"start.S", obj, "-o", p]
            elif profile == "c-libc":
                cmd = ["gcc", *flags, "-fPIE", "-pie", HERE/"baseline.c", "-o", p]
            elif profile == "c-freestanding":
                cmd = ["gcc", *flags, *freestanding, HERE/"baseline.c", HERE/"start.S", "-o", p]
            else:
                options = d/"options.zig"
                options.write_text(f"pub const workload: u8 = {number};\n")
                cmd = [zig, "build-exe", "-O", "ReleaseSmall", "-fstrip",
                       "-target", "x86_64-linux", "--dep", "options",
                       f"-Mroot={HERE/'main.zig'}", f"-Moptions={options}", f"-femit-bin={p}"]
            _, ms = run_cmd(cmd, d, commands)
            if profile == "rust-no-std+C-entry":
                ms += k_ms
            paths[name, profile] = p
            records.append((name, profile, p, ms, None, None))
    return paths, records, setup_ms


def check_all(paths):
    # Include admission boundaries, maximum output, overflow, malformed
    # Unicode/bytes, leading zeros, empty and incorrect arity.
    cases = [(str(i).encode(),) for i in
             (0, 1, 9, 10, 41, 99, 100, 101, 2**32-1, 2**32, MAX-1, MAX, MAX+1)]
    cases += [(s,) for s in (b"", b"+1", b"-1", b" 1", b"1 ", b"1x", b"1\n",
                             b"0"*21, b"0"*18+b"41", b"00041", b"\xff", "１２".encode())]
    cases += [(), (b"41", b"100")]
    rng = random.Random(SEED)
    cases += [(str(rng.randrange(MAX+1)).encode(),) for _ in range(20)]
    for (workload, profile), p in paths.items():
        for args in cases:
            r = subprocess.run([os.fsencode(p), *args], capture_output=True, timeout=5)
            if (r.returncode, r.stdout) != expected(workload, args) or r.stderr:
                raise AssertionError((workload, profile, args, r.returncode, r.stdout, r.stderr))
        # Linux /dev/full fails a nonempty write; not used for timing.
        with open("/dev/full", "wb") as dst:
            r = subprocess.run([p, "41"], stdout=dst, stderr=subprocess.PIPE, timeout=5)
        if r.returncode != 1 or r.stderr:
            raise AssertionError((workload, profile, "/dev/full", r.returncode, r.stderr))
    return len(cases)+1


def sample(path, workload, value):
    # Pipe setup excluded. Same posix_spawn/read/wait4 path for all binaries.
    rd, wr = os.pipe()
    fd_actions = [(os.POSIX_SPAWN_DUP2, wr, 1),
                  (os.POSIX_SPAWN_CLOSE, rd), (os.POSIX_SPAWN_CLOSE, wr)]
    try:
        start = time.perf_counter_ns()
        pid = os.posix_spawn(str(path), [str(path), str(value)], os.environ,
                             file_actions=fd_actions)
    except BaseException:
        os.close(rd)
        raise
    finally:
        os.close(wr)
    try:
        chunks = []
        while chunk := os.read(rd, 4096):
            chunks.append(chunk)
    finally:
        os.close(rd)
        _, status, usage = os.wait4(pid, 0)
    elapsed = time.perf_counter_ns() - start
    if (os.waitstatus_to_exitcode(status), b"".join(chunks)) != expected(workload, (str(value).encode(),)):
        raise AssertionError((path, value, status, chunks))
    return elapsed, usage.ru_maxrss


def write_tsv(path, header, rows):
    with path.open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def version(cmd):
    return subprocess.check_output(cmd, text=True).splitlines()[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=100)
    parser.add_argument("--warmups", type=int, default=10)
    parser.add_argument("--zig", default="zig")
    parser.add_argument("--cpu", type=int, help="Optional allowed CPU to pin all processes")
    parser.add_argument("--revision", required=True, help="Source Git commit tested")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("Linux x86-64 is required")
    if args.samples < 10 or args.warmups < 1:
        parser.error("at least 10 samples and one warmup required")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    lean = os.environ.get("NIYAM_LEAN")
    if not lean:
        parser.error("set NIYAM_LEAN to the pinned Lean 4.19.0 executable")
    zig = str(Path(shutil_which(args.zig)).resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    output = args.out.resolve()
    versions = {"rust": version(["rustc", "--version"]), "lean": version([lean, "--version"]),
                "gcc": version(["gcc", "--version"]), "ld": version(["ld", "--version"]),
                "zig": version([zig, "version"]), "python": platform.python_version()}
    if not versions["rust"].startswith("rustc 1.101.0") or versions["zig"] != "0.15.2":
        parser.error("expected pinned Rust 1.101.0 and Zig 0.15.2")
    commands = []
    with tempfile.TemporaryDirectory(prefix="niyam-m78-") as temp:
        paths, records, setup_ms = build_all(Path(temp), commands, zig)
        checks = check_all(paths)
        print(f"PASS: {checks} contract/fault checks per executable", flush=True)
        rng = random.Random(SEED)
        keys = list(paths)
        raw = []
        for i in range(-args.warmups, args.samples):
            rng.shuffle(keys)
            # Same per-round input across all implementations of each workload.
            value = (41, 100)[i % 2]
            for workload, profile in keys:
                ns, rss = sample(paths[workload, profile], workload, value)
                if i >= 0:
                    raw.append((i, workload, profile, value, ns, rss))
        write_tsv(output/"samples.tsv", ("round", "workload", "profile", "argument",
                  "wall_ns", "wait4_maxrss_kib"), raw)
        rows = []
        for workload, profile, p, build_ms, verify_ms, bundle_bytes in records:
            vals = sorted(r[4] for r in raw if r[1:3] == (workload, profile))
            rss = [r[5] for r in raw if r[1:3] == (workload, profile)]
            # Nearest-rank p95, no outlier deletion.
            elf = subprocess.check_output(["readelf", "-lW", p], text=True)
            dynamic = subprocess.check_output(["readelf", "-dW", p], text=True)
            deps = [line.split("[", 1)[1].split("]", 1)[0] for line in dynamic.splitlines()
                    if "(NEEDED)" in line]
            interpreter = next((line.split(": ", 1)[1].rstrip("]")
                                for line in elf.splitlines() if "Requesting program interpreter:" in line), "")
            rows.append((workload, profile, p.stat().st_size, hashlib.sha256(p.read_bytes()).hexdigest(),
                         interpreter, ",".join(deps), len(vals),
                         round(statistics.median(vals)/1000, 3), round(vals[math.ceil(.95*len(vals))-1]/1000, 3),
                         round(statistics.pstdev(vals)/1000, 3), round(statistics.median(rss), 1),
                         round(build_ms, 3), "" if verify_ms is None else round(verify_ms, 3),
                         "" if bundle_bytes is None else bundle_bytes, checks))
        write_tsv(output/"summary.tsv", ("workload", "profile", "exe_bytes", "sha256",
                  "elf_interpreter", "needed_libraries", "samples", "p50_us", "p95_us",
                  "stdev_us", "wait4_median_maxrss_kib", "build_ms_single", "verify_ms_single",
                  "bundle_bytes_including_exe", "contract_cases"), rows)
    cpuinfo = Path("/proc/cpuinfo").read_text()
    ram = Path("/proc/meminfo").read_text().splitlines()[0]
    metadata = {"revision": args.revision, "versions": versions, "platform": platform.platform(),
                "cpu": next((line.split(":", 1)[1].strip() for line in cpuinfo.splitlines()
                             if line.startswith("model name")), "unknown"),
                "ram_reported": ram, "cpu_affinity": sorted(os.sched_getaffinity(0)),
                "seed": SEED, "warmups_each": args.warmups, "samples_each": args.samples,
                "niyam_cli_cargo_setup_ms_single": setup_ms,
                "build_cache": "existing Cargo target and default Zig caches; new artifact directories",
                "source_sha256": {name: hashlib.sha256((ROOT/"examples"/(fixture+".nym")).read_bytes()).hexdigest()
                                  for name, (_, fixture) in WORKLOADS.items()},
                "commands": commands}
    (output/"environment.json").write_text(json.dumps(metadata, indent=2)+"\n")
    print(f"PASS: {len(raw)} timed launches; results in {output}", flush=True)


def shutil_which(name):
    import shutil
    path = shutil.which(name)
    if path is None:
        raise SystemExit(f"missing required tool: {name}")
    return path


if __name__ == "__main__":
    main()
