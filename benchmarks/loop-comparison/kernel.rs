#![no_std]
#![forbid(unsafe_code)]
// The shared C entry admits n <= 10_000_000 before invoking this kernel.
pub extern "C" fn kernel(mut n: u64) -> u64 {
    let mut x = 7;
    while n != 0 {
        n -= 1;
        x = if x < 50000 { x + 7919 } else { x - 40009 };
    }
    x
}
