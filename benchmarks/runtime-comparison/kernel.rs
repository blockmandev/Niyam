#![no_std]
#![forbid(unsafe_code)]

// Benchmark-only Rust kernel. The C fixture admits inputs before calling it.
#[cfg(add)]
pub extern "C" fn kernel(x: u64) -> u64 {
    x + 1
}
#[cfg(square)]
pub extern "C" fn kernel(x: u64) -> u64 {
    x * x
}
#[cfg(affine)]
pub extern "C" fn kernel(x: u64) -> u64 {
    (x - 10) * 2
}
