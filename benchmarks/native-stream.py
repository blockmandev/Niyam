"""Rebuild/verify E3 fixtures; time real single-worker scans, then sample /proc separately."""
import pathlib
import re
import statistics
import struct
import subprocess
import sys
import tempfile
import time

if sys.platform != "linux" or len(sys.argv) != 2:
    raise SystemExit("usage: python3 benchmarks/native-stream.py /path/to/niyam")
cli = str(pathlib.Path(sys.argv[1]).resolve(strict=True))
root = pathlib.Path(__file__).resolve().parent.parent
divisor = "18446744073709551615"
print("kind\tprofile\titems\trep\tvalue\tunit\tdetail", flush=True)

def run(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, check=True)

def check(out, err, profile, n):
    if profile == "native":
        assert out == b"0\n"
    else:
        assert out == b"none\n"
        assert int(re.search(rb"tested=(\d+)", err).group(1)) == n

with tempfile.TemporaryDirectory() as tmp:
    programs = {}
    for profile in ("native_stream", "native_stream_full", "native_stream_boundary"):
        source = root / "examples" / (profile + ".nym")
        bundle = pathlib.Path(tmp) / run([cli, "build-stream-machine", str(source), "512"], tmp).stdout.decode().strip()
        run([cli, "verify-stream-machine", str(bundle), "512"], tmp)
        program = bundle / "program"
        data = program.read_bytes()
        off = struct.unpack_from("<Q", data, 32)[0]
        entsize, count = struct.unpack_from("<HH", data, 54)
        headers = [struct.unpack_from("<IIQQQQQQ", data, off + i * entsize) for i in range(count)]
        assert not any(h[0] in (2, 3) or (h[0] == 1 and h[1] & 2) for h in headers)
        programs[profile] = str(program)
        print(f"size\t{profile}\t0\t1\t{len(data)}\tbytes\tverified ELF; no dynamic/interpreter/writable load", flush=True)
    for profile, n, expected in [
        ("native_stream", 0, 0), ("native_stream", 3332, 0),
        ("native_stream", 3333, 11108889), ("native_stream", 10**9, 11108889),
        ("native_stream_boundary", 4294967295, 1),
    ]:
        assert run([programs[profile], str(n)], tmp).stdout == f"{expected}\n".encode()
        print(f"result\t{profile}\t{n}\t1\t{expected}\tsquare\texpected result", flush=True)
    for n in (10**7, 10**8, 10**9):
        commands = {
            "native": [programs["native_stream_full"], str(n)],
            "host": [cli, "stream-square", "1", str(n), divisor, "1"],
        }
        timings = {profile: [] for profile in commands}
        for rep in range(1, 4):
            for profile, args in commands.items():
                start = time.perf_counter_ns()
                p = run(args, tmp)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                check(p.stdout, p.stderr, profile, n)
                timings[profile].append(elapsed)
                print(f"time\t{profile}\t{n}\t{rep}\t{elapsed:.3f}\tms\tfull scan; launch-to-exit", flush=True)
        for profile, values in timings.items():
            print(f"median\t{profile}\t{n}\t3\t{statistics.median(values):.3f}\tms\tthree trials", flush=True)
        for profile, args in commands.items():
            with subprocess.Popen(args, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
                maxima = {"VmHWM:": 0, "VmSize:": 0, "Threads:": 0}
                samples = 0
                while p.poll() is None:
                    try:
                        found = {}
                        for line in pathlib.Path(f"/proc/{p.pid}/status").read_text().splitlines():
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
                assert p.returncode == 0 and samples > 0
                check(out, err, profile, n)
                for key, value in maxima.items():
                    unit = "threads" if key == "Threads:" else "KiB"
                    print(f"{key[:-1]}\t{profile}\t{n}\t1\t{value}\t{unit}\t{samples} samples; 5ms interval", flush=True)
