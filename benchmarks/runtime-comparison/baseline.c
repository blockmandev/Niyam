/* Linux x86-64 benchmark fixture, not a Niyam runtime dependency. */
#include <stdint.h>
#include <stddef.h>
#ifndef WORKLOAD
#error Define WORKLOAD (1 add, 2 square, 3 affine)
#endif
#ifdef FREESTANDING
static long sys(long n, long a, long b, long c) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c)
                     : "rcx", "r11", "memory");
    return r;
}
static long output(const char *p, size_t n) { return sys(1, 1, (long)p, (long)n); }
#else
#include <unistd.h>
static long output(const char *p, size_t n) { return write(1, p, n); }
#endif

static int parse(const unsigned char *s, uint64_t *out) {
    uint64_t x = 0;
    size_t n = 0;
    while (*s) {
        unsigned d = (unsigned)*s++ - '0';
        if (++n > 20 || d > 9 || x > (UINT64_MAX - d) / 10) return 0;
        x = x * 10 + d;
    }
    *out = x;
    return n != 0;
}
static int admitted(uint64_t x) {
#if WORKLOAD == 1
    return x < UINT64_MAX;
#elif WORKLOAD == 2
    return x <= UINT32_MAX;
#elif WORKLOAD == 3
    return x >= 10 && x <= 100;
#else
#error Unknown workload
#endif
}
#ifdef RUST_KERNEL
extern uint64_t kernel(uint64_t) __asm__(RUST_KERNEL);
#else
static uint64_t kernel(uint64_t x) {
#if WORKLOAD == 1
    return x + 1;
#elif WORKLOAD == 2
    return x * x;
#else
    return (x - 10) * 2;
#endif
}
#endif
static int run(int argc, char **argv) {
    uint64_t x;
    if (argc != 2 || !parse((const unsigned char *)argv[1], &x) || !admitted(x))
        return 2;
    x = kernel(x);
    char buf[32];
    size_t i = sizeof buf;
    buf[--i] = '\n';
    do {
        buf[--i] = (char)('0' + x % 10);
        x /= 10;
    } while (x);
    size_t len = sizeof buf - i;
    return output(buf + i, len) == (long)len ? 0 : 1;
}
#ifdef FREESTANDING
/* Entry assembly calls this with the original Linux process stack. */
__attribute__((noreturn)) void entry(uint64_t *stack) {
    int status = run((int)stack[0], (char **)(stack + 1));
    sys(60, status, 0, 0);
    __builtin_unreachable();
}
#else
int main(int argc, char **argv) { return run(argc, argv); }
#endif
