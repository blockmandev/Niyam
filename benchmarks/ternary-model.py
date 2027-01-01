#!/usr/bin/env python3
"""r10 experimental synthetic ternary inference oracle, negative rejection, and P1 harness.

Validates unpacked integer matvec oracle parity, fail-closed negative rejections,
lossy INT8 KV cache error bounds against f32, and reproducible P1 phase-separated
measurements across cache-resident and DRAM-resident working sets.

Scope: experimental synthetic ternary inference only (Rust-hosted kernels and
Python orchestration -- not compiler-generated Niyam machine code, not trained-model
serving, not GGUF/safetensors compatibility, and not Linux hardware sign-off when
executed on non-Linux or unpinned hosts).
"""

import argparse
import ctypes
import json
import math
import os
import pathlib
import platform
import struct
import subprocess
import sys
import tempfile
import time

# Expected 8-byte file header magic for `NYMMDL01` synthetic checkpoints.
# Topic: ternary model oracle
MAGIC = b"NYMMDL01"
# Fixed byte-tokenizer vocabulary size (256 byte values plus BOS and EOS).
# Topic: ternary model oracle
VOCAB = 258
# Token ID marking beginning-of-sequence in the synthetic byte tokenizer.
# Topic: ternary model oracle
BOS = 256
# Number of attention heads per transformer layer in the `NYMMDL01` layout.
# Topic: ternary model oracle
HEADS = 4
# Epsilon added to RMSNorm denominators to avoid division by zero.
# Topic: ternary model oracle
EPS = 1e-5
# Maximum permitted checkpoint file size in bytes (32 MiB cap).
# Topic: ternary model oracle
MAX_FILE_BYTES = 32 * 1024 * 1024
# Minimum repeated timing samples required per cell under the P1 protocol.
# Topic: ternary model oracle
MIN_P1_SAMPLES = 15
# Per-subprocess wall-clock timeout in seconds for compiled benchmark binaries.
# Topic: ternary model oracle
SUBPROCESS_TIMEOUT_S = 180
# Packed and sparse ternary kernel mode names exercised by the oracle harness.
# Topic: ternary model oracle
SUPPORTED_MODES = ("avx2", "vnni", "vbmi", "packed1", "packed2", "packed4", "groups", "signs")


def exe_name(base: str) -> str:
    """Returns a platform-appropriate executable filename (`.exe` on Windows).

    Callers: `compile_binaries`.
    Topic: ternary model benchmark
    """
    return f"{base}.exe" if os.name == "nt" else base


def parse_kv_stderr(text: str) -> dict[str, str]:
    """Parses whitespace-separated `key=value` telemetry tokens emitted on stderr.

    Callers: `run_checked`, `verify_model_parity`, `measure_matvec_cell`, `measure_model_cell`.
    Topic: ternary model telemetry
    """
    parsed: dict[str, str] = {}
    for token in text.split():
        if "=" in token:
            k, v = token.split("=", 1)
            parsed[k] = v
    return parsed


def windows_peak_rss_kib(handle: int) -> int | None:
    """Reads a finished Windows child process's peak working set in KiB via stdlib `ctypes`.

    Returns `None` cleanly on non-Windows hosts or if the Win32 query fails.
    Callers: `run_process`.
    Topic: ternary model telemetry
    """
    if os.name != "nt":
        return None
    try:
        from ctypes import wintypes

        class ProcessMemoryCounters(ctypes.Structure):
            """Win32 `PROCESS_MEMORY_COUNTERS` layout for `K32GetProcessMemoryInfo`.

            Topic: ternary model telemetry
            """

            _fields_ = [
                ("cb", wintypes.DWORD),
                ("PageFaultCount", wintypes.DWORD),
                ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t),
                ("PeakPagefileUsage", ctypes.c_size_t),
            ]

        k32 = ctypes.windll.kernel32
        k32.K32GetProcessMemoryInfo.argtypes = [
            wintypes.HANDLE,
            ctypes.POINTER(ProcessMemoryCounters),
            wintypes.DWORD,
        ]
        k32.K32GetProcessMemoryInfo.restype = wintypes.BOOL
        counters = ProcessMemoryCounters()
        counters.cb = ctypes.sizeof(ProcessMemoryCounters)
        if k32.K32GetProcessMemoryInfo(handle, ctypes.byref(counters), counters.cb):
            return int(counters.PeakWorkingSetSize // 1024)
    except Exception:
        return None
    return None


def extract_rss_kib(stderr_kv: dict[str, str], win_rss: int | None) -> int | None:
    """Combines Linux child `/proc/self/status` `VmHWM` and Windows `PeakWorkingSetSize` in KiB.

    Callers: `run_process`.
    Topic: ternary model telemetry
    """
    raw = stderr_kv.get("peak_rss_kib")
    if raw is not None and raw.isdigit():
        return int(raw)
    return win_rss


def run_process(
    cmd: list[str],
    *,
    input_bytes: bytes | None = None,
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> tuple[int, bytes, str, float, int | None]:
    """Runs a bounded subprocess, closing handles cleanly and capturing wall time and peak RSS.

    Callers: `run_checked`, `assert_fails_closed`, `probe_supported_modes`.
    Topic: ternary model benchmark
    """
    t0 = time.perf_counter_ns()
    with subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE if input_bytes is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:
        try:
            stdout, stderr_raw = proc.communicate(input=input_bytes, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise RuntimeError(f"command timed out after {timeout_s}s: {' '.join(cmd)}")
        win_rss = windows_peak_rss_kib(int(proc._handle)) if os.name == "nt" else None
        code = proc.returncode
    wall_ms = (time.perf_counter_ns() - t0) / 1e6
    stderr_text = stderr_raw.decode("utf-8", errors="replace")
    rss_kib = extract_rss_kib(parse_kv_stderr(stderr_text), win_rss)
    return code, stdout, stderr_text, wall_ms, rss_kib


def run_checked(
    cmd: list[str],
    *,
    input_bytes: bytes | None = None,
    timeout_s: int = SUBPROCESS_TIMEOUT_S,
) -> tuple[bytes, dict[str, str], str, float, int | None]:
    """Executes a subprocess and raises `RuntimeError` with stderr diagnostics on non-zero exit.

    Callers: `compile_binaries`, `verify_matvec_parity`, `verify_model_parity`, P1 samplers.
    Topic: ternary model benchmark
    """
    code, stdout, stderr_text, wall_ms, rss_kib = run_process(
        cmd, input_bytes=input_bytes, timeout_s=timeout_s
    )
    if code != 0:
        raise RuntimeError(f"command failed (exit {code}): {' '.join(cmd)}\n{stderr_text}")
    return stdout, parse_kv_stderr(stderr_text), stderr_text, wall_ms, rss_kib


def read_text_opt(path: pathlib.Path) -> str | None:
    """Reads and strips a UTF-8 file if present, returning `None` cleanly when absent.

    Callers: `detect_git_commit`, `detect_linux_caches`, `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    try:
        text = path.read_text(encoding="utf-8", errors="replace").strip()
        return text if text else None
    except OSError:
        return None


def resolve_git_dir(repo_root: pathlib.Path) -> pathlib.Path | None:
    """Resolves `.git` for both standard checkouts and linked Git worktrees.

    Callers: `detect_git_commit`.
    Topic: ternary model telemetry
    """
    dot_git = repo_root / ".git"
    if dot_git.is_dir():
        return dot_git
    raw = read_text_opt(dot_git)
    if raw and raw.startswith("gitdir:"):
        target = pathlib.Path(raw[len("gitdir:") :].strip())
        return target if target.is_absolute() else (repo_root / target).resolve()
    return None


def lookup_git_ref(base_dir: pathlib.Path, ref_name: str) -> str | None:
    """Resolves a Git reference from a loose ref file or `packed-refs`.

    Callers: `detect_git_commit`.
    Topic: ternary model telemetry
    """
    loose = read_text_opt(base_dir / ref_name)
    if loose:
        return loose
    packed = read_text_opt(base_dir / "packed-refs")
    if not packed:
        return None
    for line in packed.splitlines():
        line = line.strip()
        if not line or line.startswith(("#", "^")):
            continue
        parts = line.split()
        if len(parts) >= 2 and parts[1] == ref_name:
            return parts[0]
    return None


def detect_git_commit(repo_root: pathlib.Path) -> str:
    """Reads HEAD commit SHA directly from `.git` metadata without spawning `git`.

    Callers: `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    git_dir = resolve_git_dir(repo_root)
    if not git_dir:
        return "unavailable"
    head = read_text_opt(git_dir / "HEAD")
    if not head:
        return "unavailable"
    if not head.startswith("ref:"):
        return head if len(head) >= 7 else "unavailable"
    ref_name = head[len("ref:") :].strip()
    sha = lookup_git_ref(git_dir, ref_name)
    if sha:
        return sha
    commondir = read_text_opt(git_dir / "commondir")
    if commondir:
        cpath = pathlib.Path(commondir)
        common_dir = cpath if cpath.is_absolute() else (git_dir / cpath).resolve()
        sha = lookup_git_ref(common_dir, ref_name)
        if sha:
            return sha
    return "unavailable"


def parse_size_bytes(raw: str) -> int | None:
    """Parses Linux sysfs cache size strings like `32K` or `16384K` into exact bytes.

    Callers: `detect_linux_caches`.
    Topic: ternary model telemetry
    """
    text = raw.strip().upper()
    if text.endswith("K") and text[:-1].isdigit():
        return int(text[:-1]) * 1024
    if text.endswith("M") and text[:-1].isdigit():
        return int(text[:-1]) * 1024 * 1024
    if text.isdigit():
        return int(text)
    return None


def detect_linux_caches() -> dict[str, int]:
    """Reads L1d/L2/LLC cache byte sizes from Linux `/sys/devices/system/cpu/cpu0/cache`.

    Callers: `detect_cache_sizes`.
    Topic: ternary model telemetry
    """
    base = pathlib.Path("/sys/devices/system/cpu/cpu0/cache")
    if not base.is_dir():
        return {}
    found: dict[str, int] = {}
    for idx_dir in sorted(base.glob("index*")):
        lvl = read_text_opt(idx_dir / "level")
        ctype = read_text_opt(idx_dir / "type")
        size_raw = read_text_opt(idx_dir / "size")
        size_b = parse_size_bytes(size_raw) if size_raw else None
        if not lvl or not ctype or size_b is None:
            continue
        if lvl == "1" and ctype.lower() == "data":
            found["l1d_bytes"] = size_b
        elif lvl == "2":
            found["l2_bytes"] = size_b
        elif lvl == "3":
            found["llc_bytes"] = size_b
    return found


def detect_macos_sysctl(key: str) -> str | None:
    """Queries a single read-only macOS `sysctl -n` key with a bounded timeout.

    Callers: `detect_cpu_model`, `detect_cache_sizes`.
    Topic: ternary model telemetry
    """
    if sys.platform != "darwin":
        return None
    try:
        proc = subprocess.run(
            ["sysctl", "-n", key], capture_output=True, text=True, timeout=5, check=False
        )
        val = proc.stdout.strip()
        return val if proc.returncode == 0 and val else None
    except OSError:
        return None


def detect_cache_sizes() -> dict[str, int | str]:
    """Detects CPU cache sizes portably across Linux and macOS, reporting unavailable honestly.

    Callers: `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    if sys.platform.startswith("linux"):
        caches = detect_linux_caches()
        if caches:
            return caches
    if sys.platform == "darwin":
        found: dict[str, int | str] = {}
        for field, key in [
            ("l1d_bytes", "hw.l1dcachesize"),
            ("l2_bytes", "hw.l2cachesize"),
            ("llc_bytes", "hw.l3cachesize"),
        ]:
            val = detect_macos_sysctl(key)
            if val and val.isdigit():
                found[field] = int(val)
        if found:
            return found
    return {"status": f"unavailable (no portable cache sysfs on {platform.system()})"}


def detect_cpu_model() -> str:
    """Detects host CPU model name portably across Linux, macOS, and Windows.

    Callers: `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    if sys.platform.startswith("linux"):
        cpuinfo = read_text_opt(pathlib.Path("/proc/cpuinfo"))
        if cpuinfo:
            for line in cpuinfo.splitlines():
                if line.startswith(("model name", "Model")) and ":" in line:
                    val = line.split(":", 1)[1].strip()
                    if val:
                        return val
    if sys.platform == "darwin":
        brand = detect_macos_sysctl("machdep.cpu.brand_string")
        if brand:
            return brand
    if os.name == "nt":
        try:
            import winreg

            key_path = r"HARDWARE\DESCRIPTION\System\CentralProcessor\0"
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, key_path) as key:
                name, _ = winreg.QueryValueEx(key, "ProcessorNameString")
                if isinstance(name, str) and name.strip():
                    return name.strip()
        except OSError:
            pass
    return os.environ.get("PROCESSOR_IDENTIFIER") or platform.processor() or "unavailable"


def configure_portable_affinity() -> tuple[str, list[int]]:
    """Pins to one logical CPU on Linux when supported; leaves OS default cleanly on Windows/macOS.

    Callers: `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    if hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"):
        try:
            allowed = sorted(os.sched_getaffinity(0))
            if allowed:
                os.sched_setaffinity(0, {allowed[0]})
                return f"pinned_cpu={allowed[0]} (initial_allowed={allowed})", allowed
        except OSError as exc:
            return f"unavailable ({exc})", []
    return (
        f"unavailable (host OS {platform.system()} default scheduler; no sched_setaffinity)",
        [],
    )


def probe_supported_modes(sparse_exe: pathlib.Path) -> list[str]:
    """Queries `ternary-sparse supported <mode>` for every hardware SIMD/sparse mode.

    Callers: `collect_host_metadata`, `verify_matvec_parity`, `run_matvec_p1`.
    Topic: ternary model telemetry
    """
    modes: list[str] = []
    for mode in SUPPORTED_MODES:
        code, _, _, _, _ = run_process([str(sparse_exe), "supported", mode], timeout_s=15)
        if code == 0:
            modes.append(mode)
    return modes


def detect_rss_method() -> str:
    """Reports the active portable child peak RSS measurement mechanism for this host OS.

    Callers: `collect_host_metadata`.
    Topic: ternary model telemetry
    """
    if sys.platform.startswith("linux"):
        return "/proc/self/status VmHWM (KiB)"
    if os.name == "nt":
        return "Windows K32GetProcessMemoryInfo PeakWorkingSetSize (KiB)"
    return f"unavailable (portable stdlib on {platform.system()})"


def collect_host_metadata(
    repo_root: pathlib.Path,
    sparse_exe: pathlib.Path,
    rustc_version: str,
) -> dict[str, object]:
    """Collects portable P1 host metadata and explicit execution/TCB boundaries.

    Callers: `main`.
    Topic: ternary model telemetry
    """
    affinity_text, _ = configure_portable_affinity()
    supported = probe_supported_modes(sparse_exe)
    governor = (
        read_text_opt(pathlib.Path("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"))
        or "unavailable"
    )
    is_linux_pinned = (
        sys.platform.startswith("linux")
        and platform.machine().lower() in ("x86_64", "amd64")
        and affinity_text.startswith("pinned_cpu=")
        and governor != "unavailable"
    )
    signoff = (
        "linux_x86_64_pinned"
        if is_linux_pinned
        else "portable_host_validation_not_linux_hardware_signoff"
    )
    return {
        "schema_version": "niyam-r10-p1-v1",
        "workload_scope": "experimental_synthetic_ternary_inference_only",
        "execution_layer": "rust_hosted_kernels_and_python_orchestration_not_compiler_generated_niyam",
        "hardware_signoff": signoff,
        "commit": detect_git_commit(repo_root),
        "host_os": platform.system(),
        "sys_platform": sys.platform,
        "host_arch": platform.machine(),
        "kernel": read_text_opt(pathlib.Path("/proc/version"))
        or f"{platform.system()} {platform.release()} ({platform.version()})",
        "cpu_model": detect_cpu_model(),
        "logical_cores": os.cpu_count() or 1,
        "supported_simd_modes": supported,
        "cache_sizes": detect_cache_sizes(),
        "numa_online_nodes": read_text_opt(pathlib.Path("/sys/devices/system/node/online"))
        or "unavailable",
        "cpu_governor": governor,
        "cpu_affinity": affinity_text,
        "rss_method": detect_rss_method(),
        "python_version": platform.python_version(),
        "rustc_version": rustc_version,
    }


def classify_working_set(active_bytes: int, nominal: str, caches: dict[str, int | str]) -> str:
    """Classifies working-set residency against detected L2/LLC sizes or honest nominal tiers.

    Callers: `run_matvec_p1`, `run_model_p1`.
    Topic: ternary model telemetry
    """
    l2 = caches.get("l2_bytes")
    llc = caches.get("llc_bytes")
    if isinstance(l2, int) and isinstance(llc, int):
        if active_bytes <= l2:
            return "cache_resident_l2"
        if active_bytes <= llc:
            return "cache_resident_llc"
        return "dram_resident_gt_llc"
    return nominal


def pack5_row_py(trits: list[int]) -> bytes:
    """Encodes ternary weights in `{0, 1, 2}` (representing `{-1, 0, +1}`) to base-3 pack5 bytes.

    Pads any partial final 5-trit group with canonical zero (`1`).
    Callers: `build_matvec_fixture`, `verify_negative_sparse_rejections`.
    Topic: ternary model oracle
    """
    out = bytearray()
    for i in range(0, len(trits), 5):
        code = 0
        mul = 1
        for k in range(5):
            t = trits[i + k] if i + k < len(trits) else 1
            if t not in (0, 1, 2):
                raise ValueError(f"invalid trit {t}")
            code += t * mul
            mul *= 3
        out.append(code)
    return bytes(out)


def encode_groups_py(packed_row: bytes) -> bytes:
    """Encodes one dense pack5 row into sparse 64-byte `groups` tiles (mask + non-121 bytes).

    Callers: `build_matvec_fixture`, `verify_negative_sparse_rejections`.
    Topic: ternary model oracle
    """
    out = bytearray()
    for i in range(0, len(packed_row), 64):
        tile = packed_row[i : i + 64]
        mask = 0
        nz = bytearray()
        for lane, b in enumerate(tile):
            if b != 121:
                mask |= 1 << lane
                nz.append(b)
        out.extend(struct.pack("<Q", mask))
        out.extend(nz)
    return bytes(out)


def encode_signs_py(trits: list[int]) -> bytes:
    """Encodes one ternary row (`{0, 1, 2}`) into sparse 64-element `signs` tiles.

    Callers: `build_matvec_fixture`.
    Topic: ternary model oracle
    """
    out = bytearray()
    for i in range(0, len(trits), 64):
        tile = trits[i : i + 64]
        mask = 0
        signs = 0
        count = 0
        for lane, t in enumerate(tile):
            if t != 1:
                mask |= 1 << lane
                if t == 2:
                    signs |= 1 << count
                count += 1
        out.extend(struct.pack("<Q", mask))
        sign_bytes = (count + 7) // 8
        out.extend(struct.pack("<Q", signs)[:sign_bytes])
    return bytes(out)


def unpacked_matvec_oracle(weights: list[list[int]], cols: int, acts: bytes) -> bytes:
    """Independent unpacked integer matvec oracle for multi-token signed `i8` activations.

    Computes exact dot products over weights in `{-1, 0, +1}`, validates signed `i32` bounds,
    and returns little-endian `i32` bytes matching `ternary-sparse` stdout format.
    Callers: `verify_matvec_parity`, `run_matvec_p1`.
    Topic: ternary model oracle
    """
    if not acts or len(acts) % cols != 0:
        raise ValueError("invalid activation length")
    out = bytearray()
    for start in range(0, len(acts), cols):
        tok = [b - 256 if b >= 128 else b for b in acts[start : start + cols]]
        for row in weights:
            acc = 0
            for t, x in zip(row, tok):
                if t not in (0, 1, 2):
                    raise ValueError(f"invalid trit {t}")
                acc += (t - 1) * x
            if acc < -(1 << 31) or acc >= (1 << 31):
                raise OverflowError(f"i32 accumulator overflow: {acc}")
            out.extend(struct.pack("<i", acc))
    return bytes(out)


def build_matvec_fixture(rows: int, cols: int, tokens: int) -> tuple[bytes, bytes, bytes, bytes, bytes]:
    """Builds deterministic activations, dense/sparse weights, and unpacked oracle output.

    Exercises all ternary weights `{-1, 0, +1}` (all-0, all--1, all-+1, sparse zero tile, mixed),
    extreme `i8` activations (`-128, 127, -1, 0, 1`), and canonical zero 5-trit tail padding.
    Callers: `verify_matvec_parity`.
    Topic: ternary model oracle
    """
    acts_list = bytearray()
    edge = (0x80, 0x7F, 0xFF, 0x00, 0x01)
    for t in range(tokens):
        for c in range(cols):
            if t == 0:
                acts_list.append(edge[c % 5])
            elif t == 1:
                acts_list.append(0x80)
            elif t == 2:
                acts_list.append(0x7F)
            else:
                acts_list.append((c * 17 + t * 29 + (c ^ t)) & 0xFF)
    acts = bytes(acts_list)
    weights: list[list[int]] = []
    packed = bytearray()
    groups = bytearray()
    signs = bytearray()
    for r in range(rows):
        row = []
        for c in range(cols):
            if r == 0:
                row.append(1)
            elif r == 1:
                row.append(0)
            elif r == 2:
                row.append(2)
            elif r == 3 and c < 64:
                row.append(1)
            else:
                row.append((r * 2 + c) % 3)
        weights.append(row)
        p = pack5_row_py(row)
        packed.extend(p)
        groups.extend(encode_groups_py(p))
        signs.extend(encode_signs_py(row))
    expected = unpacked_matvec_oracle(weights, cols, acts)
    return acts, bytes(packed), bytes(groups), bytes(signs), expected


def unpack_pack5_matrix_py(codes: bytes, rows: int, cols: int) -> list[list[int]]:
    """Independently validates and unpacks a dense pack5 matrix into explicit `{-1, 0, +1}` rows.

    Rejects codes `>= 243` and non-canonical tail padding trits (`!= 1`).
    Callers: `parse_nymmdl_checkpoint`.
    Topic: ternary model oracle
    """
    stride = (cols + 4) // 5
    if len(codes) != rows * stride:
        raise ValueError("pack5 byte length mismatch")
    rem = cols % 5
    matrix: list[list[int]] = []
    for r in range(rows):
        row_bytes = codes[r * stride : (r + 1) * stride]
        trits: list[int] = []
        for g_idx, b in enumerate(row_bytes):
            if b >= 243:
                raise ValueError(f"invalid pack5 code {b}")
            q = b
            for pos in range(5):
                digit = q % 3
                q //= 3
                col_idx = g_idx * 5 + pos
                if col_idx < cols:
                    trits.append(digit - 1)
                elif rem != 0 and digit != 1:
                    raise ValueError(f"non-canonical padding trit {digit} in byte {b}")
        matrix.append(trits)
    return matrix


def read_nymmdl_matrix(
    raw: bytes, off: int, rows: int, cols: int
) -> tuple[tuple[float, list[list[int]]], int]:
    """Reads and unpacks one gain + dense pack5 matrix section at byte offset `off`.

    Callers: `parse_nymmdl_checkpoint`.
    Topic: ternary model oracle
    """
    (gain,) = struct.unpack_from("<f", raw, off)
    off += 4
    if not math.isfinite(gain) or gain <= 0.0 or gain > 4.0:
        raise ValueError(f"invalid gain {gain}")
    nbytes = rows * ((cols + 4) // 5)
    weights = unpack_pack5_matrix_py(raw[off : off + nbytes], rows, cols)
    return (gain, weights), off + nbytes


def parse_nymmdl_checkpoint(raw: bytes) -> dict[str, object]:
    """Independently parses and validates a binary `NYMMDL01` checkpoint into unpacked weights.

    Callers: `verify_python_checkpoint_oracle`.
    Topic: ternary model oracle
    """
    if len(raw) < 24 or raw[:8] != MAGIC:
        raise ValueError("invalid NYMMDL01 magic or truncated header")
    d, ctx, layers_n, vocab = struct.unpack_from("<4I", raw, 8)
    if vocab != VOCAB:
        raise ValueError(f"unexpected vocab {vocab}")
    off = 24
    emb_count = vocab * d
    embeddings = list(struct.unpack_from(f"<{emb_count}f", raw, off))
    off += emb_count * 4
    layers = []
    for _ in range(layers_n):
        qkv, off = read_nymmdl_matrix(raw, off, 3 * d, d)
        o_mat, off = read_nymmdl_matrix(raw, off, d, d)
        gate_up, off = read_nymmdl_matrix(raw, off, 4 * d, d)
        down, off = read_nymmdl_matrix(raw, off, d, 2 * d)
        layers.append({"qkv": qkv, "o": o_mat, "gate_up": gate_up, "down": down})
    output, off = read_nymmdl_matrix(raw, off, vocab, d)
    if off != len(raw):
        raise ValueError(f"checkpoint trailing bytes: {len(raw) - off}")
    return {"d": d, "ctx": ctx, "layers": layers, "embeddings": embeddings, "output": output}


def py_unpacked_project(mat: tuple[float, list[list[int]]], x: list[float]) -> list[float]:
    """Independent Python unpacked integer matvec projection matching AI10 quantization scaling.

    Callers: `py_unpacked_model_step`.
    Topic: ternary model oracle
    """
    gain, weights = mat
    cols = len(x)
    peak = max((abs(v) for v in x), default=0.0)
    scale = 1.0 if peak == 0.0 else max(peak / 127.0, 1.1754943508222875e-38)
    quant = [max(-127, min(127, int(math.copysign(math.floor(abs(v / scale) + 0.5), v / scale)))) for v in x]
    factor = (scale / math.sqrt(cols)) * gain
    out: list[float] = []
    for row in weights:
        acc = 0
        for w, q in zip(row, quant):
            acc += w * q
        out.append(acc * factor)
    return out


def py_rms(x: list[float]) -> list[float]:
    """Applies unit-gain RMSNorm for the independent Python checkpoint oracle.

    Callers: `py_unpacked_model_step`.
    Topic: ternary model oracle
    """
    inv = 1.0 / math.sqrt(sum(v * v for v in x) / len(x) + EPS)
    return [v * inv for v in x]


def py_rotate(vec: list[float], pos: int) -> list[float]:
    """Applies RoPE rotation pairs for position `pos` in the independent Python oracle.

    Callers: `py_unpacked_model_step`.
    Topic: ternary model oracle
    """
    out = list(vec)
    h = len(out) // HEADS
    for head in range(HEADS):
        for i in range(h // 2):
            angle = pos * (10000.0 ** (-(2 * i) / h))
            c, s = math.cos(angle), math.sin(angle)
            j = head * h + 2 * i
            a, b = out[j], out[j + 1]
            out[j] = a * c - b * s
            out[j + 1] = a * s + b * c
    return out


def py_unpacked_model_step(parsed: dict[str, object], tokens: list[int]) -> list[float]:
    """Evaluates a multi-layer parsed checkpoint prefix in pure Python with unpacked integer matvec.

    Callers: `verify_python_checkpoint_oracle`.
    Topic: ternary model oracle
    """
    d = int(parsed["d"])
    h = d // HEADS
    emb = parsed["embeddings"]
    hidden = [emb[t * d : (t + 1) * d] for t in tokens]
    for layer in parsed["layers"]:
        qs, ks, vs = [], [], []
        for p, x in enumerate(hidden):
            qkv = py_unpacked_project(layer["qkv"], py_rms(x))
            qs.append(py_rotate(qkv[:d], p))
            ks.append(py_rotate(qkv[d : 2 * d], p))
            vs.append(qkv[2 * d :])
        next_hidden = []
        for p, x in enumerate(hidden):
            attn = [0.0] * d
            for head in range(HEADS):
                s0, s1 = head * h, (head + 1) * h
                scores = [
                    sum(qs[p][i] * ks[t][i] for i in range(s0, s1)) / math.sqrt(h)
                    for t in range(p + 1)
                ]
                m = max(scores)
                exps = [math.exp(sc - m) for sc in scores]
                denom = sum(exps)
                for i in range(s0, s1):
                    attn[i] = sum((exps[t] / denom) * vs[t][i] for t in range(p + 1))
            out = py_unpacked_project(layer["o"], attn)
            res = [a + b for a, b in zip(out, x)]
            gate = py_unpacked_project(layer["gate_up"], py_rms(res))
            ff = [(gate[i] / (1.0 + math.exp(-gate[i]))) * gate[2 * d + i] for i in range(2 * d)]
            down = py_unpacked_project(layer["down"], ff)
            next_hidden.append([a + b for a, b in zip(down, res)])
        hidden = next_hidden
    return py_unpacked_project(parsed["output"], py_rms(hidden[-1]))


def compile_binaries(bench_dir: pathlib.Path, tmp: pathlib.Path) -> tuple[dict[str, pathlib.Path], str]:
    """Compiles release and `--test` binaries for `ternary-transformer.rs` and `ternary-sparse.rs`.

    Callers: `main`.
    Topic: ternary model benchmark
    """
    ver_out, _, _, _, _ = run_checked(["rustc", "--version"], timeout_s=30)
    rustc_ver = ver_out.decode("utf-8", errors="replace").strip()
    bins = {
        "model": tmp / exe_name("ternary-model"),
        "model_test": tmp / exe_name("ternary-model-tests"),
        "sparse": tmp / exe_name("ternary-sparse"),
        "sparse_test": tmp / exe_name("ternary-sparse-tests"),
    }
    builds = [
        (bench_dir / "ternary-transformer.rs", bins["model"], False),
        (bench_dir / "ternary-transformer.rs", bins["model_test"], True),
        (bench_dir / "ternary-sparse.rs", bins["sparse"], False),
        (bench_dir / "ternary-sparse.rs", bins["sparse_test"], True),
    ]
    for src, dst, is_test in builds:
        cmd = ["rustc", "--edition=2024", "-C", "opt-level=3", "-D", "warnings"]
        if is_test:
            cmd.append("--test")
        cmd.extend([str(src), "-o", str(dst)])
        run_checked(cmd, timeout_s=180)
    return bins, rustc_ver


def run_rust_unit_gates(bins: dict[str, pathlib.Path]) -> dict[str, int]:
    """Runs compiled Rust unit test suites and verifies key oracle and poison-rejection tests pass.

    Callers: `main`.
    Topic: ternary model oracle
    """
    model_out, _, _, _, _ = run_checked([str(bins["model_test"])], timeout_s=120)
    model_text = model_out.decode("utf-8", errors="replace")
    required_model = [
        "model::tests::layer_position_skew_poisons_session ... ok",
        "model::tests::unpacked_reference_matches_scalar_and_auto ... ok",
        "model::tests::rejects_all_invalid_pack5_codes_gains_and_padding ... ok",
        "model::tests::malformed_checkpoint_rejected ... ok",
    ]
    for marker in required_model:
        if marker not in model_text:
            raise RuntimeError(f"missing required Rust model test pass: {marker}")
    sparse_out, _, _, _, _ = run_checked([str(bins["sparse_test"])], timeout_s=120)
    sparse_text = sparse_out.decode("utf-8", errors="replace")
    required_sparse = [
        "session::tests::changing_vectors_exact_and_ordered ... ok",
        "session::tests::rejects_shape_corruption_and_sink_failure ... ok",
        "tests::reject_bad_masks_codes_sign_padding ... ok",
    ]
    for marker in required_sparse:
        if marker not in sparse_text:
            raise RuntimeError(f"missing required Rust sparse test pass: {marker}")
    return {
        "model_rust_tests_passed": model_text.count(" ... ok"),
        "sparse_rust_tests_passed": sparse_text.count(" ... ok"),
    }


def verify_matvec_parity(sparse_exe: pathlib.Path, supported: list[str]) -> int:
    """Verifies `ternary-sparse` scalar, SIMD, fork/join, and persistent stream modes against Python oracle.

    Callers: `main`.
    Topic: ternary model oracle
    """
    checked = 0
    worker_hi = min(4, max(1, os.cpu_count() or 1))
    cols_list = [1, 3, 5, 6, 7, 13, 63, 64, 65, 127, 128, 129, 319, 320, 321]
    for cols in cols_list:
        rows, tokens = 7, 4
        acts, packed, groups, signs, expected = build_matvec_fixture(rows, cols, tokens)
        modes = ["scalar", "fixed-scalar", "auto"]
        for simd_mode in supported:
            modes.append(simd_mode)
            modes.append(f"fixed-{simd_mode}")
        for mode in modes:
            base = mode.removeprefix("fixed-")
            w = groups if base == "groups" else (signs if base == "signs" else packed)
            w_counts = [1, worker_hi] if worker_hi > 1 else [1]
            for workers in w_counts:
                cmd = [
                    str(sparse_exe),
                    f"stream-{mode}",
                    str(rows),
                    str(cols),
                    str(tokens),
                    str(workers),
                    "0",
                ]
                out, _, _, _, _ = run_checked(cmd, input_bytes=acts + w)
                if out != expected:
                    raise RuntimeError(f"matvec oracle mismatch: mode={mode} cols={cols} w={workers}")
                checked += 1
        # Also verify direct single-token fork/join (`parallel-*`).
        tok0 = acts[:cols]
        exp0 = expected[: rows * 4]
        for pmode in ["scalar"] + [m for m in ("avx2", "packed2", "groups", "signs") if m in supported]:
            w = groups if pmode == "groups" else (signs if pmode == "signs" else packed)
            cmd = [str(sparse_exe), f"parallel-{pmode}", str(rows), str(cols), "1", str(worker_hi)]
            out, _, _, _, _ = run_checked(cmd, input_bytes=tok0 + w)
            if out != exp0:
                raise RuntimeError(f"parallel fork/join mismatch: mode={pmode} cols={cols}")
            checked += 1
    return checked


def verify_python_checkpoint_oracle(model_exe: pathlib.Path, tmp: pathlib.Path) -> int:
    """Cross-checks raw `.nymmdl` checkpoints in Python and Rust unpacked reference against scalar/auto.

    Callers: `main`.
    Topic: ternary model oracle
    """
    checked = 0
    for d, layers, ctx in [(8, 2, 4), (24, 2, 4)]:
        chk = tmp / f"oracle_{d}_{layers}_{ctx}.nymmdl"
        run_checked([str(model_exe), "model", "make", str(chk), str(d), str(ctx), str(layers)])
        parsed = parse_nymmdl_checkpoint(chk.read_bytes())
        ref_out, _, _, _, _ = run_checked([str(model_exe), "model", "reference", str(chk), str(ctx)])
        sc_out, _, _, _, _ = run_checked(
            [str(model_exe), "model", "score", str(chk), "scalar", "f32", str(ctx)]
        )
        au_out, _, _, _, _ = run_checked(
            [str(model_exe), "model", "score", str(chk), "auto", "f32", str(ctx)]
        )
        if sc_out != au_out:
            raise RuntimeError(f"scalar/auto bitwise mismatch on ({d},{layers},{ctx})")
        ref_vals = struct.unpack(f"<{ctx * VOCAB}f", ref_out)
        sc_vals = struct.unpack(f"<{ctx * VOCAB}f", sc_out)
        max_rust_diff = max(abs(a - b) for a, b in zip(ref_vals, sc_vals))
        if max_rust_diff > 1e-5:
            raise RuntimeError(f"unpacked Rust reference drift {max_rust_diff} on ({d},{layers},{ctx})")
        tokens: list[int] = []
        for step in range(ctx):
            tokens.append(BOS if step == 0 else (step * 37 + 17) % 256)
            py_logits = py_unpacked_model_step(parsed, tokens)
            step_slice = sc_vals[step * VOCAB : (step + 1) * VOCAB]
            max_py_diff = max(abs(a - b) for a, b in zip(py_logits, step_slice))
            if max_py_diff > 2e-4:
                raise RuntimeError(
                    f"independent Python unpacked oracle drift {max_py_diff} on ({d},{layers},{ctx}) step={step}"
                )
            checked += 1
    return checked


def compute_i8_vs_f32_metrics(f32_bytes: bytes, i8_bytes: bytes, steps: int) -> dict[str, object]:
    """Computes `max_abs`, `rmse`, and non-BOS `top1_agreement` for lossy `i8` KV vs `f32` baseline.

    Callers: `verify_benchmark_checkpoints`, `run_model_p1`.
    Topic: ternary model oracle
    """
    ref = struct.unpack(f"<{len(f32_bytes) // 4}f", f32_bytes)
    got = struct.unpack(f"<{len(i8_bytes) // 4}f", i8_bytes)
    if not all(math.isfinite(x) for x in ref) or not all(math.isfinite(x) for x in got):
        raise RuntimeError("non-finite logits encountered")
    diffs = [abs(a - b) for a, b in zip(ref, got)]
    max_abs = max(diffs)
    rmse = math.sqrt(sum(x * x for x in diffs) / len(diffs))
    agree = 0
    for i in range(0, len(ref), VOCAB):
        best_ref = max((j for j in range(VOCAB) if j != BOS), key=lambda j: ref[i + j])
        best_got = max((j for j in range(VOCAB) if j != BOS), key=lambda j: got[i + j])
        if best_ref == best_got:
            agree += 1
    return {
        "max_abs_vs_f32": max_abs,
        "rmse_vs_f32": rmse,
        "top1_agreement": f"{agree}/{steps}",
    }


def verify_single_checkpoint(
    model_exe: pathlib.Path, tmp: pathlib.Path, tier: str, d: int, layers: int, ctx: int, steps: int
) -> dict[str, object]:
    """Generates and pre-verifies one benchmark checkpoint across scalar, auto, reference, and i8.

    Callers: `verify_benchmark_checkpoints`.
    Topic: ternary model oracle
    """
    chk = tmp / f"model_{d}_{layers}_{ctx}.nymmdl"
    run_checked([str(model_exe), "model", "make", str(chk), str(d), str(ctx), str(layers)])
    if d <= 128 and steps >= 8:
        ref_steps = min(steps, 16)
        ref_out, _, _, _, _ = run_checked(
            [str(model_exe), "model", "reference", str(chk), str(ref_steps)]
        )
        sc_ref, _, _, _, _ = run_checked(
            [str(model_exe), "model", "score", str(chk), "scalar", "f32", str(ref_steps)]
        )
        r_vals = struct.unpack(f"<{ref_steps * VOCAB}f", ref_out)
        s_vals = struct.unpack(f"<{ref_steps * VOCAB}f", sc_ref)
        if max(abs(a - b) for a, b in zip(r_vals, s_vals)) > 1e-5:
            raise RuntimeError(f"reference mismatch on benchmark shape ({d},{layers},{ctx})")
    cache_out: dict[str, bytes] = {}
    cache_meta: dict[str, dict[str, str]] = {}
    cache_cold: dict[tuple[str, str], tuple[float, dict[str, str], int | None]] = {}
    for cache in ("f32", "i8"):
        sc_b, sc_kv, _, sc_wall, sc_rss = run_checked(
            [str(model_exe), "model", "score", str(chk), "scalar", cache, str(steps)]
        )
        au_b, au_kv, _, au_wall, au_rss = run_checked(
            [str(model_exe), "model", "score", str(chk), "auto", cache, str(steps)]
        )
        if len(sc_b) != steps * VOCAB * 4 or sc_b != au_b:
            raise RuntimeError(f"scalar/auto parity failure on ({d},{layers},{ctx}) {cache}")
        cache_out[cache] = sc_b
        cache_meta[cache] = sc_kv
        cache_cold[("scalar", cache)] = (sc_wall, sc_kv, sc_rss)
        cache_cold[("auto", cache)] = (au_wall, au_kv, au_rss)
    return {
        "tier": tier,
        "path": chk,
        "checkpoint_bytes": chk.stat().st_size,
        "f32_digest": cache_meta["f32"]["logits_fnv1a64"],
        "i8_digest": cache_meta["i8"]["logits_fnv1a64"],
        "i8_vs_f32": compute_i8_vs_f32_metrics(cache_out["f32"], cache_out["i8"], steps),
        "cold": cache_cold,
    }


def verify_greedy_generation(model_exe: pathlib.Path, gen_chk: pathlib.Path) -> dict[str, str]:
    """Verifies deterministic greedy byte generation matches identically between scalar and auto.

    Callers: `verify_benchmark_checkpoints`.
    Topic: ternary model oracle
    """
    gen_report: dict[str, str] = {}
    for cache in ("f32", "i8"):
        a_out, _, _, _, _ = run_checked(
            [str(model_exe), "model", "generate", str(gen_chk), "scalar", cache, "Niyam", "32"]
        )
        b_out, _, _, _, _ = run_checked(
            [str(model_exe), "model", "generate", str(gen_chk), "auto", cache, "Niyam", "32"]
        )
        if a_out != b_out or not b_out:
            raise RuntimeError(f"greedy generation scalar/auto mismatch for cache={cache}")
        gen_report[cache] = b_out.hex()
    return gen_report


def verify_benchmark_checkpoints(
    model_exe: pathlib.Path,
    tmp: pathlib.Path,
    shapes: list[tuple[str, int, int, int, int]],
) -> tuple[dict[tuple[int, int, int, int], dict[str, object]], dict[str, str]]:
    """Pre-verifies all benchmark checkpoints and greedy generation before timing starts.

    Callers: `main`.
    Topic: ternary model oracle
    """
    verified = {
        (d, layers, ctx, steps): verify_single_checkpoint(
            model_exe, tmp, tier, d, layers, ctx, steps
        )
        for tier, d, layers, ctx, steps in shapes
    }
    gen_chk = verified[(128, 4, 64, 64)]["path"]
    return verified, verify_greedy_generation(model_exe, gen_chk)


def assert_fails_closed(
    cmd: list[str], label: str, *, input_bytes: bytes | None = None
) -> None:
    """Asserts a negative test case exits non-zero and emits zero stdout bytes before computation.

    Callers: `check_rejected_payload`, `verify_negative_model_rejections`, `verify_sparse_*`.
    Topic: ternary model oracle
    """
    code, stdout, stderr_text, _, _ = run_process(cmd, input_bytes=input_bytes, timeout_s=30)
    if code == 0:
        raise RuntimeError(f"negative case unexpectedly succeeded ({label}): {' '.join(cmd)}")
    if stdout:
        raise RuntimeError(
            f"negative case emitted {len(stdout)} stdout bytes before failing ({label})"
        )
    if not stderr_text.strip():
        raise RuntimeError(f"negative case failed without stderr diagnostic ({label})")


def check_rejected_payload(
    model_exe: pathlib.Path, bad_path: pathlib.Path, payload: bytes, label: str
) -> None:
    """Writes a mutated checkpoint payload to `bad_path` and asserts `model score` fails closed.

    Callers: `verify_negative_header_and_embeddings`, `verify_negative_gains_codes_and_eof`.
    Topic: ternary model oracle
    """
    bad_path.write_bytes(payload)
    assert_fails_closed(
        [str(model_exe), "model", "score", str(bad_path), "scalar", "f32", "1"], label
    )


def verify_negative_header_and_embeddings(
    model_exe: pathlib.Path, bad_path: pathlib.Path, good: bytes, first_gain: int
) -> int:
    """Verifies truncated prefixes, malformed magic/header/shape/vocab, and invalid embeddings fail closed.

    Callers: `verify_negative_model_rejections`.
    Topic: ternary model oracle
    """
    rejected = 0
    cuts = (0, 1, 7, 8, 12, 16, 20, 23, 24, 25, first_gain - 1, first_gain + 3, first_gain + 4, len(good) - 1)
    for cut in cuts:
        check_rejected_payload(model_exe, bad_path, good[:cut], f"truncated_prefix_{cut}")
        rejected += 1
    header_mutations = [
        ("bad_magic_ver", 0, b"NYMMDL02"),
        ("bad_magic_zero", 0, b"\x00"),
        ("bad_dim_zero", 8, struct.pack("<I", 0)),
        ("bad_dim_odd", 8, struct.pack("<I", 7)),
        ("bad_dim_over", 8, struct.pack("<I", 1032)),
        ("bad_ctx_zero", 12, struct.pack("<I", 0)),
        ("bad_ctx_over", 12, struct.pack("<I", 257)),
        ("bad_layers_zero", 16, struct.pack("<I", 0)),
        ("bad_layers_over", 16, struct.pack("<I", 9)),
        ("bad_vocab_zero", 20, struct.pack("<I", 0)),
        ("bad_vocab_low", 20, struct.pack("<I", 257)),
        ("bad_vocab_high", 20, struct.pack("<I", 259)),
    ]
    for label, off, patch in header_mutations:
        buf = bytearray(good)
        buf[off : off + len(patch)] = patch
        check_rejected_payload(model_exe, bad_path, bytes(buf), label)
        rejected += 1
    for label, val in [
        ("emb_nan", float("nan")),
        ("emb_pos_inf", float("inf")),
        ("emb_neg_inf", float("-inf")),
        ("emb_over_pos", 1000.5),
        ("emb_over_neg", -1000.5),
    ]:
        buf = bytearray(good)
        buf[24:28] = struct.pack("<f", val)
        check_rejected_payload(model_exe, bad_path, bytes(buf), label)
        rejected += 1
    return rejected


def verify_negative_gains_codes_and_eof(
    model_exe: pathlib.Path, bad_path: pathlib.Path, good: bytes, first_gain: int
) -> int:
    """Verifies invalid gains, pack5 codes 243..255, nonzero tail padding, and trailing bytes fail closed.

    Callers: `verify_negative_model_rejections`.
    Topic: ternary model oracle
    """
    rejected = 0
    for label, gain in [
        ("gain_zero", 0.0),
        ("gain_neg_zero", -0.0),
        ("gain_neg", -1.0),
        ("gain_nan", float("nan")),
        ("gain_pos_inf", float("inf")),
        ("gain_neg_inf", float("-inf")),
        ("gain_over", 4.0001),
    ]:
        buf = bytearray(good)
        buf[first_gain : first_gain + 4] = struct.pack("<f", gain)
        check_rejected_payload(model_exe, bad_path, bytes(buf), label)
        rejected += 1
    for bad_code in range(243, 256):
        buf = bytearray(good)
        buf[first_gain + 4] = bad_code
        check_rejected_payload(model_exe, bad_path, bytes(buf), f"pack5_code_{bad_code}")
        rejected += 1
    for bad_tail in (0, 242, 121 - 27, 121 + 27, 121 - 81, 121 + 81):
        buf = bytearray(good)
        buf[first_gain + 5] = bad_tail
        check_rejected_payload(model_exe, bad_path, bytes(buf), f"nonzero_padding_tail_{bad_tail}")
        rejected += 1
    check_rejected_payload(model_exe, bad_path, good + b"\x00", "trailing_1_byte")
    check_rejected_payload(model_exe, bad_path, good + b"\x00" * 16, "trailing_16_bytes")
    return rejected + 2


def verify_negative_model_rejections(model_exe: pathlib.Path, tmp: pathlib.Path) -> int:
    """Runs all r10 checkpoint negative rejection cases including oversized metadata and context exhaustion.

    Callers: `main`.
    Topic: ternary model oracle
    """
    good_path = tmp / "neg_good.nymmdl"
    bad_path = tmp / "neg_bad.nymmdl"
    run_checked([str(model_exe), "model", "make", str(good_path), "8", "2", "1"])
    good = good_path.read_bytes()
    first_gain = 24 + VOCAB * 8 * 4
    rejected = verify_negative_header_and_embeddings(model_exe, bad_path, good, first_gain)
    rejected += verify_negative_gains_codes_and_eof(model_exe, bad_path, good, first_gain)
    oversized = tmp / "neg_oversized.nymmdl"
    with oversized.open("wb") as f:
        f.write(good)
        f.seek(MAX_FILE_BYTES)
        f.write(b"\x00")
    try:
        assert_fails_closed(
            [str(model_exe), "model", "score", str(oversized), "scalar", "f32", "1"],
            "oversized_metadata_len",
        )
        rejected += 1
    finally:
        oversized.unlink(missing_ok=True)
    assert_fails_closed(
        [str(model_exe), "model", "score", str(good_path), "scalar", "f32", "3"],
        "score_context_exhausted",
    )
    assert_fails_closed(
        [str(model_exe), "model", "generate", str(good_path), "scalar", "f32", "AB", "1"],
        "generate_context_exhausted",
    )
    return rejected + 2


def verify_sparse_bad_codes(
    sparse_exe: pathlib.Path,
    rows: int,
    cols: int,
    tokens: int,
    acts: bytes,
    packed: bytes,
    dense_modes: list[str],
) -> int:
    """Verifies every out-of-range 5-trit code `243..=255` fails closed across sparse CLI modes.

    Callers: `verify_negative_sparse_rejections`.
    Topic: ternary model oracle
    """
    rejected = 0
    for bad_code in range(243, 256):
        bw = bytearray(packed)
        bw[0] = bad_code
        for mode in dense_modes:
            assert_fails_closed(
                [str(sparse_exe), mode, str(rows), str(cols), str(tokens), "2", "0"],
                f"sparse_{mode}_code_{bad_code}",
                input_bytes=acts + bytes(bw),
            )
            rejected += 1
    return rejected


def verify_negative_sparse_rejections(sparse_exe: pathlib.Path, supported: list[str]) -> int:
    """Verifies `ternary-sparse` rejects invalid codes, nonzero tail padding, truncation, and trailing bytes.

    Callers: `main`.
    Topic: ternary model oracle
    """
    rows, cols, tokens = 4, 6, 2
    acts, packed, groups, _, _ = build_matvec_fixture(rows, cols, tokens)
    stride = (cols + 4) // 5
    dense_modes = ["stream-scalar", "stream-fixed-scalar", "stream-auto"]
    rejected = verify_sparse_bad_codes(sparse_exe, rows, cols, tokens, acts, packed, dense_modes)
    for bad_tail in (0, 242, 121 - 3, 121 + 81):
        bw = bytearray(packed)
        bw[stride - 1] = bad_tail
        for mode in dense_modes:
            assert_fails_closed(
                [str(sparse_exe), mode, str(rows), str(cols), str(tokens), "2", "0"],
                f"sparse_{mode}_pad_{bad_tail}",
                input_bytes=acts + bytes(bw),
            )
            rejected += 1
        if "groups" in supported:
            bad_groups = b"".join(
                encode_groups_py(bytes(bw[r * stride : (r + 1) * stride])) for r in range(rows)
            )
            assert_fails_closed(
                [str(sparse_exe), "stream-groups", str(rows), str(cols), str(tokens), "2", "0"],
                f"sparse_groups_pad_{bad_tail}",
                input_bytes=acts + bad_groups,
            )
            rejected += 1
    for label, payload in [("sparse_dense_truncated", acts + packed[:-1]), ("sparse_dense_trailing", acts + packed + b"\x00")]:
        assert_fails_closed(
            [str(sparse_exe), "stream-scalar", str(rows), str(cols), str(tokens), "2", "0"],
            label,
            input_bytes=payload,
        )
        rejected += 1
    if "groups" in supported:
        assert_fails_closed(
            [str(sparse_exe), "stream-groups", str(rows), str(cols), str(tokens), "2", "0"],
            "sparse_groups_trailing",
            input_bytes=acts + groups + b"\x00",
        )
        rejected += 1
    return rejected


def sorted_median(vals: list[float]) -> float:
    """Computes the exact median of a non-empty sorted list of floats.

    Callers: `summarize_ms`.
    Topic: ternary model telemetry
    """
    n = len(vals)
    mid = n // 2
    return vals[mid] if n % 2 == 1 else 0.5 * (vals[mid - 1] + vals[mid])


def summarize_ms(samples_ms: list[float]) -> dict[str, float]:
    """Computes median, Tukey IQR, unbiased sample stddev (`n-1`), nearest-rank p95, min, max.

    Callers: `measure_matvec_cell`, `measure_model_cell`.
    Topic: ternary model telemetry
    """
    s = sorted(samples_ms)
    n = len(s)
    med = sorted_median(s)
    if n == 1:
        lower, upper = s, s
    elif n % 2 == 1:
        lower, upper = s[: n // 2], s[n // 2 + 1 :]
    else:
        lower, upper = s[: n // 2], s[n // 2 :]
    iqr = max(0.0, sorted_median(upper) - sorted_median(lower))
    mean = sum(s) / n
    stddev = math.sqrt(sum((x - mean) ** 2 for x in s) / (n - 1)) if n > 1 else 0.0
    p95_idx = min(n - 1, max(0, (95 * n + 99) // 100 - 1))
    return {
        "median_ms": med,
        "iqr_ms": iqr,
        "stddev_ms": stddev,
        "p95_ms": s[p95_idx],
        "min_ms": s[0],
        "max_ms": s[-1],
    }


def collect_matvec_samples(
    cmd: list[str], payload: bytes, expected: bytes, warmup: int, samples: int
) -> tuple[dict[str, list[float]], str, int, list[int]]:
    """Runs warmup + timed matvec subprocess invocations while checking exact oracle output.

    Callers: `measure_matvec_cell`.
    Topic: ternary model benchmark
    """
    for _ in range(warmup):
        out, _, _, _, _ = run_checked(cmd, input_bytes=payload)
        if out != expected:
            raise RuntimeError(f"matvec warmup parity failure: {' '.join(cmd)}")
    series: dict[str, list[float]] = {k: [] for k in ("setup", "decode", "compute", "barrier", "exec", "wall")}
    rss_vals: list[int] = []
    selected, weight_bytes = "", 0
    for _ in range(samples):
        out, kv, _, wall_ms, rss_kib = run_checked(cmd, input_bytes=payload)
        if out != expected:
            raise RuntimeError(f"matvec sample parity failure: {' '.join(cmd)}")
        selected = kv.get("selected_mode", selected)
        weight_bytes = int(kv.get("weight_bytes", weight_bytes))
        series["setup"].append(int(kv.get("setup_ns", "0")) / 1e6)
        series["decode"].append(int(kv.get("decode_ns", "0")) / 1e6)
        series["compute"].append(int(kv.get("compute_ns", "0")) / 1e6)
        series["barrier"].append(int(kv.get("barrier_ns", "0")) / 1e6)
        series["exec"].append(int(kv.get("execution_ns", "0")) / 1e6)
        series["wall"].append(wall_ms)
        if rss_kib is not None:
            rss_vals.append(rss_kib)
    return series, selected, weight_bytes, rss_vals


def measure_matvec_cell(
    sparse_exe: pathlib.Path,
    tier: str,
    shape: tuple[int, int, int],
    mode: str,
    workers: int,
    payload: bytes,
    expected: bytes,
    warmup: int,
    samples: int,
    caches: dict[str, int | str],
) -> dict[str, object]:
    """Summarizes repeated phase-separated matvec timings and working-set residency for one cell.

    Callers: `run_matvec_p1`.
    Topic: ternary model benchmark
    """
    rows, cols, tokens = shape
    cmd = [str(sparse_exe), f"stream-{mode}", str(rows), str(cols), str(tokens), str(workers), "0"]
    series, selected, weight_bytes, rss_vals = collect_matvec_samples(
        cmd, payload, expected, warmup, samples
    )
    weight_bytes = weight_bytes or (len(payload) - tokens * cols)
    active_bytes = weight_bytes + tokens * cols + rows * 4
    stats = summarize_ms(series["exec"])
    return {
        "kind": "matvec",
        "working_set_tier": classify_working_set(active_bytes, tier, caches),
        "shape": f"{rows}x{cols}x{tokens}",
        "mode": mode,
        "selected": selected or mode,
        "workers": workers,
        "samples": samples,
        "active_bytes": active_bytes,
        "weight_bytes": weight_bytes,
        "setup_ms": sorted_median(sorted(series["setup"])),
        "decode_ms": sorted_median(sorted(series["decode"])),
        "compute_ms": sorted_median(sorted(series["compute"])),
        "barrier_ms": sorted_median(sorted(series["barrier"])),
        "execution_ms": stats["median_ms"],
        "iqr_ms": stats["iqr_ms"],
        "stddev_ms": stats["stddev_ms"],
        "p95_ms": stats["p95_ms"],
        "wall_ms": sorted_median(sorted(series["wall"])),
        "peak_rss_kib": max(rss_vals) if rss_vals else None,
        "parity_ok": True,
    }


def build_large_matvec_fixture(sparse_exe: pathlib.Path, tmp: pathlib.Path) -> tuple[bytes, bytes]:
    """Builds the 8192x8192 (13.43 MiB weight) two-token streaming matvec fixture and verifies its oracle.

    Callers: `run_matvec_p1`.
    Topic: ternary model oracle
    """
    large_dir = tmp / "matvec_large"
    large_dir.mkdir(exist_ok=True)
    run_checked([str(sparse_exe), "make", "8192", "8192", "33", "random", str(large_dir)])
    dense_raw = (large_dir / "pack5.bin").read_bytes()
    act0, w_large = dense_raw[:8192], dense_raw[8192:]
    payload = act0 + bytes(b ^ 0x5A for b in act0) + w_large
    exp, _, _, _, _ = run_checked(
        [str(sparse_exe), "stream-scalar", "8192", "8192", "2", "1", "0"], input_bytes=payload
    )
    if exp[: 8192 * 4] != (large_dir / "expected.bin").read_bytes():
        raise RuntimeError("8192x8192 first-token oracle mismatch against fixture expected.bin")
    return payload, exp


def run_matvec_p1(
    sparse_exe: pathlib.Path,
    tmp: pathlib.Path,
    supported: list[str],
    warmup: int,
    samples: int,
    caches: dict[str, int | str],
) -> list[dict[str, object]]:
    """Measures P1 cache-resident (`256x256`) and streaming (`8192x8192`) matvec workloads.

    Callers: `main`.
    Topic: ternary model benchmark
    """
    worker_hi = min(4, max(1, os.cpu_count() or 1))
    fast_simd = next((m for m in ("packed2", "vnni", "avx2") if m in supported), None)
    modes: list[tuple[str, int]] = [("scalar", 1), ("fixed-scalar", worker_hi)]
    if fast_simd:
        modes.extend([(fast_simd, worker_hi), (f"fixed-{fast_simd}", worker_hi)])
    acts_s, packed_s, _, _, exp_s = build_matvec_fixture(256, 256, 16)
    payload_l, exp_l = build_large_matvec_fixture(sparse_exe, tmp)
    tiers = [
        ("nominal_cache_resident_sub_64kib", (256, 256, 16), acts_s + packed_s, exp_s),
        ("nominal_llc_dram_streaming_13mib", (8192, 8192, 2), payload_l, exp_l),
    ]
    return [
        measure_matvec_cell(sparse_exe, tier, shape, mode, w, payload, exp, warmup, samples, caches)
        for tier, shape, payload, exp in tiers
        for mode, w in modes
    ]


def parse_bench_samples(
    stdout: bytes, samples: int, expected_digest: str, label: str
) -> dict[str, list[float]]:
    """Parses `model bench` TSV rows and verifies every sample digest matches the verified oracle.

    Callers: `measure_model_cell`.
    Topic: ternary model telemetry
    """
    lines = stdout.decode("utf-8").strip().splitlines()
    if len(lines) != samples + 1:
        raise RuntimeError(f"expected {samples} sample rows for {label}, got {len(lines) - 1}")
    series: dict[str, list[float]] = {k: [] for k in ("setup", "decode", "compute", "barrier", "exec")}
    for row in lines[1:]:
        _, s_ns, d_ns, c_ns, b_ns, e_ns, digest = row.split("\t")
        if digest != expected_digest:
            raise RuntimeError(f"bench sample digest mismatch for {label}")
        series["setup"].append(int(s_ns) / 1e6)
        series["decode"].append(int(d_ns) / 1e6)
        series["compute"].append(int(c_ns) / 1e6)
        series["barrier"].append(int(b_ns) / 1e6)
        series["exec"].append(int(e_ns) / 1e6)
    return series


def measure_model_cell(
    model_exe: pathlib.Path,
    info: dict[str, object],
    shape: tuple[int, int, int, int],
    mode: str,
    cache: str,
    warmup: int,
    samples: int,
    caches: dict[str, int | str],
) -> dict[str, object]:
    """Runs `model bench` for one `(shape, mode, cache)` cell and aggregates P1 phase statistics.

    Callers: `run_model_p1`.
    Topic: ternary model benchmark
    """
    d, layers, ctx, steps = shape
    expected_digest = str(info["f32_digest"] if cache == "f32" else info["i8_digest"])
    cmd = [
        str(model_exe), "model", "bench", str(info["path"]),
        mode, cache, str(steps), str(warmup), str(samples),
    ]
    stdout, kv, _, wall_ms, rss_kib = run_checked(cmd, timeout_s=600)
    series = parse_bench_samples(stdout, samples, expected_digest, f"({d},{layers},{ctx}) {mode}/{cache}")
    stats = summarize_ms(series["exec"])
    w_bytes, kv_bytes, sc_bytes = int(kv["weight_bytes"]), int(kv["kv_bytes"]), int(kv["scratch_bytes"])
    active = w_bytes + kv_bytes + sc_bytes
    cold_wall, cold_kv, cold_rss = info["cold"][(mode, cache)]
    rss_candidates = [x for x in (rss_kib, cold_rss) if x is not None]
    i8_err = info["i8_vs_f32"]
    return {
        "kind": "model",
        "working_set_tier": classify_working_set(active, str(info["tier"]), caches),
        "dim": d, "layers": layers, "context": ctx, "steps": steps,
        "cache": cache, "mode": mode, "selected": kv["mode"], "samples": samples,
        "cold_wall_ms": cold_wall, "cold_setup_ms": int(cold_kv["setup_ns"]) / 1e6,
        "warm_setup_ms": sorted_median(sorted(series["setup"])),
        "decode_ms": sorted_median(sorted(series["decode"])),
        "compute_ms": sorted_median(sorted(series["compute"])),
        "barrier_ms": sorted_median(sorted(series["barrier"])),
        "execution_ms": stats["median_ms"], "iqr_ms": stats["iqr_ms"],
        "stddev_ms": stats["stddev_ms"], "p95_ms": stats["p95_ms"], "bench_wall_ms": wall_ms,
        "checkpoint_bytes": info["checkpoint_bytes"], "weight_bytes": w_bytes,
        "kv_bytes": kv_bytes, "scratch_bytes": sc_bytes, "active_bytes": active,
        "peak_rss_kib": max(rss_candidates) if rss_candidates else None,
        "max_abs_vs_f32": 0.0 if cache == "f32" else i8_err["max_abs_vs_f32"],
        "rmse_vs_f32": 0.0 if cache == "f32" else i8_err["rmse_vs_f32"],
        "top1_agreement": f"{steps}/{steps}" if cache == "f32" else i8_err["top1_agreement"],
        "parity_ok": True,
    }


def run_model_p1(
    model_exe: pathlib.Path,
    verified: dict[tuple[int, int, int, int], dict[str, object]],
    shapes: list[tuple[str, int, int, int, int]],
    warmup: int,
    samples: int,
    caches: dict[str, int | str],
) -> list[dict[str, object]]:
    """Measures P1 model tiers across cache-resident, LLC, and DRAM-resident working sets.

    Callers: `main`.
    Topic: ternary model benchmark
    """
    rows: list[dict[str, object]] = []
    variants = [("scalar", "f32"), ("auto", "f32"), ("scalar", "i8"), ("auto", "i8")]
    for idx, (_, d, layers, ctx, steps) in enumerate(shapes):
        shape = (d, layers, ctx, steps)
        order = list(variants) if idx % 2 == 0 else list(reversed(variants))
        for mode, cache in order:
            rows.append(
                measure_model_cell(
                    model_exe, verified[shape], shape, mode, cache, warmup, samples, caches
                )
            )
    return rows


def print_tsv_results(
    model_rows: list[dict[str, object]], matvec_rows: list[dict[str, object]]
) -> None:
    """Prints deterministic TSV tables for model and matvec P1 runs to stdout.

    Callers: `main`.
    Topic: ternary model telemetry
    """
    print(
        "dim\tlayers\tcontext\tsteps\tsamples\tcache\tmode\tselected\tworking_set_tier\t"
        "cold_setup_ms\twarm_setup_ms\tdecode_ms\tcompute_ms\tbarrier_ms\texecution_ms\t"
        "iqr_ms\tstddev_ms\tp95_ms\tcheckpoint_bytes\tweight_bytes\tkv_bytes\tscratch_bytes\t"
        "active_bytes\trss_kib\tmax_abs_vs_f32\trmse_vs_f32\ttop1_agreement\tparity_ok",
        flush=True,
    )
    for r in model_rows:
        rss = str(r["peak_rss_kib"]) if r["peak_rss_kib"] is not None else "unavailable"
        print(
            f"{r['dim']}\t{r['layers']}\t{r['context']}\t{r['steps']}\t{r['samples']}\t"
            f"{r['cache']}\t{r['mode']}\t{r['selected']}\t{r['working_set_tier']}\t"
            f"{r['cold_setup_ms']:.3f}\t{r['warm_setup_ms']:.3f}\t{r['decode_ms']:.3f}\t"
            f"{r['compute_ms']:.3f}\t{r['barrier_ms']:.3f}\t{r['execution_ms']:.3f}\t"
            f"{r['iqr_ms']:.3f}\t{r['stddev_ms']:.3f}\t{r['p95_ms']:.3f}\t"
            f"{r['checkpoint_bytes']}\t{r['weight_bytes']}\t{r['kv_bytes']}\t{r['scratch_bytes']}\t"
            f"{r['active_bytes']}\t{rss}\t{r['max_abs_vs_f32']:.9g}\t"
            f"{r['rmse_vs_f32']:.9g}\t{r['top1_agreement']}\t{r['parity_ok']}",
            flush=True,
        )
    print(
        "# matvec_p1\tshape\tworking_set_tier\tmode\tselected\tworkers\tsamples\t"
        "setup_ms\tdecode_ms\tcompute_ms\tbarrier_ms\texecution_ms\tiqr_ms\tstddev_ms\t"
        "p95_ms\tweight_bytes\tactive_bytes\trss_kib\tparity_ok",
        flush=True,
    )
    for r in matvec_rows:
        rss = str(r["peak_rss_kib"]) if r["peak_rss_kib"] is not None else "unavailable"
        print(
            f"matvec_p1\t{r['shape']}\t{r['working_set_tier']}\t{r['mode']}\t{r['selected']}\t"
            f"{r['workers']}\t{r['samples']}\t{r['setup_ms']:.3f}\t{r['decode_ms']:.3f}\t"
            f"{r['compute_ms']:.3f}\t{r['barrier_ms']:.3f}\t{r['execution_ms']:.3f}\t"
            f"{r['iqr_ms']:.3f}\t{r['stddev_ms']:.3f}\t{r['p95_ms']:.3f}\t"
            f"{r['weight_bytes']}\t{r['active_bytes']}\t{rss}\t{r['parity_ok']}",
            flush=True,
        )


def parse_args() -> argparse.Namespace:
    """Parses CLI flags while enforcing >=15 P1 timing samples by default.

    Callers: `main`.
    Topic: ternary model benchmark
    """
    parser = argparse.ArgumentParser(
        description="r10 experimental synthetic ternary oracle, rejection suite, and P1 benchmark."
    )
    parser.add_argument("--samples", type=int, default=MIN_P1_SAMPLES)
    parser.add_argument("--warmup", type=int, default=2)
    parser.add_argument("--allow-short-samples", action="store_true")
    parser.add_argument("--parity-only", action="store_true")
    parser.add_argument("--json-out", type=pathlib.Path, default=None)
    args = parser.parse_args()
    if args.samples < 1 or args.warmup < 0 or args.warmup > 32:
        parser.error("invalid --samples or --warmup bounds")
    if not args.parity_only and args.samples < MIN_P1_SAMPLES and not args.allow_short_samples:
        parser.error(f"P1 requires --samples >= {MIN_P1_SAMPLES} (or pass --allow-short-samples)")
    return args


def emit_stderr_summary(
    env_meta: dict[str, object],
    parity_summary: dict[str, object],
    gen_report: dict[str, str],
) -> None:
    """Writes host telemetry, execution/TCB boundaries, parity counts, and generation hashes to stderr.

    Callers: `main`.
    Topic: ternary model telemetry
    """
    supported = list(env_meta["supported_simd_modes"])
    print(
        f"r10_env: os={env_meta['host_os']} arch={env_meta['host_arch']} "
        f"cores={env_meta['logical_cores']} cpu={env_meta['cpu_model']} "
        f"simd={','.join(supported) or 'scalar_only'} governor={env_meta['cpu_governor']} "
        f"affinity={env_meta['cpu_affinity']} rss_method={env_meta['rss_method']}",
        file=sys.stderr,
    )
    print(
        f"r10_boundary: scope={env_meta['workload_scope']} "
        f"execution_layer={env_meta['execution_layer']} "
        f"hardware_signoff={env_meta['hardware_signoff']}",
        file=sys.stderr,
    )
    print(
        f"r10_parity_gate: PASSED rust_model_tests={parity_summary['model_rust_tests_passed']} "
        f"rust_sparse_tests={parity_summary['sparse_rust_tests_passed']} "
        f"matvec_oracle_cases={parity_summary['matvec_oracle_cases_checked']} "
        f"py_model_steps={parity_summary['python_unpacked_checkpoint_steps_checked']} "
        f"neg_model_rejected={parity_summary['negative_model_cases_rejected']} "
        f"neg_sparse_rejected={parity_summary['negative_sparse_cases_rejected']} "
        f"layer_skew_poison=PASS",
        file=sys.stderr,
    )
    for cache, hex_out in gen_report.items():
        print(
            f"generation {cache}: {len(hex_out) // 2} bytes, scalar/auto identical; hex={hex_out}",
            file=sys.stderr,
        )


def main() -> int:
    """Runs the pre-timing oracle parity gate, negative rejection suite, and P1 timing suite.

    Topic: ternary model benchmark
    """
    args = parse_args()
    bench_dir = pathlib.Path(__file__).resolve().parent
    shapes = [
        ("nominal_cache_resident_sub_1mib", 128, 4, 64, 64),
        ("nominal_llc_resident_5mib", 512, 4, 128, 128),
        ("nominal_llc_edge_12mib", 1024, 4, 64, 64),
        ("nominal_dram_resident_37mib", 1024, 8, 256, 8),
    ]
    with tempfile.TemporaryDirectory() as tmp_raw:
        tmp = pathlib.Path(tmp_raw)
        bins, rustc_ver = compile_binaries(bench_dir, tmp)
        env_meta = collect_host_metadata(bench_dir.parent, bins["sparse"], rustc_ver)
        supported, caches = list(env_meta["supported_simd_modes"]), dict(env_meta["cache_sizes"])
        rust_tests = run_rust_unit_gates(bins)
        matvec_checked = verify_matvec_parity(bins["sparse"], supported)
        py_model_checked = verify_python_checkpoint_oracle(bins["model"], tmp)
        verified_models, gen_report = verify_benchmark_checkpoints(bins["model"], tmp, shapes)
        neg_model = verify_negative_model_rejections(bins["model"], tmp)
        neg_sparse = verify_negative_sparse_rejections(bins["sparse"], supported)
        parity_summary: dict[str, object] = {
            "passed": True,
            "model_rust_tests_passed": rust_tests["model_rust_tests_passed"],
            "sparse_rust_tests_passed": rust_tests["sparse_rust_tests_passed"],
            "matvec_oracle_cases_checked": matvec_checked,
            "python_unpacked_checkpoint_steps_checked": py_model_checked,
            "benchmark_checkpoints_verified": len(verified_models),
            "negative_model_cases_rejected": neg_model,
            "negative_sparse_cases_rejected": neg_sparse,
            "layer_position_skew_poison_verified": True,
            "generation_parity_hex": gen_report,
        }
        model_rows, matvec_rows = [], []
        if not args.parity_only:
            matvec_rows = run_matvec_p1(bins["sparse"], tmp, supported, args.warmup, args.samples, caches)
            model_rows = run_model_p1(bins["model"], verified_models, shapes, args.warmup, args.samples, caches)
            print_tsv_results(model_rows, matvec_rows)
        emit_stderr_summary(env_meta, parity_summary, gen_report)
        if args.json_out is not None:
            report = {
                "environment": env_meta,
                "parity_gate": parity_summary,
                "model_p1": model_rows,
                "matvec_p1": matvec_rows,
            }
            args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
