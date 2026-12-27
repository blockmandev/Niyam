"""Child-only Linux x86-64 fault injection, no ptrace or package dependencies.

Run on the verified heap_word executable: mmap failure is caused by RLIMIT_AS;
munmap failure is injected with a seccomp ERRNO filter in a fresh child only.
Requires permission to install unprivileged seccomp in the child.
"""
import ctypes
import platform
import resource
import subprocess
import sys

if platform.system() != "Linux" or platform.machine() != "x86_64":
    raise SystemExit("requires Linux x86-64")
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 benchmarks/heap-failure-check.py /path/to/program")

def small_address_space():
    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024 * 1024,) * 2)

class Filter(ctypes.Structure):
    _fields_ = [("code", ctypes.c_ushort), ("jt", ctypes.c_ubyte),
                ("jf", ctypes.c_ubyte), ("k", ctypes.c_uint32)]

class Fprog(ctypes.Structure):
    _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.POINTER(Filter))]

def deny_munmap():
    # BPF loads syscall number; returns EINVAL for syscall 11 only.
    ins = (Filter * 4)(Filter(0x20, 0, 0, 0), Filter(0x15, 0, 1, 11),
                       Filter(0x06, 0, 0, 0x00050016), Filter(0x06, 0, 0, 0x7fff0000))
    prog = Fprog(len(ins), ins)
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(38, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "no_new_privs")
    if libc.prctl(22, 2, ctypes.byref(prog), 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "seccomp")

print("case\texit_code\tstdout_bytes")
for label, arg, hook, code in [
    ("mmap_resource_limit", "1048575", small_address_space, 3),
    ("munmap_seccomp_errno", "42", deny_munmap, 4),
]:
    out = subprocess.run([sys.argv[1], arg], preexec_fn=hook, capture_output=True)
    assert out.returncode == code and out.stdout == b"", (label, out)
    print(f"{label}\t{out.returncode}\t{len(out.stdout)}")
