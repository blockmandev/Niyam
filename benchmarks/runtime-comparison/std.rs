#![forbid(unsafe_code)]
use std::{io::Write, os::unix::ffi::OsStrExt};

fn parse(s: &[u8]) -> Option<u64> {
    if s.is_empty() || s.len() > 20 {
        return None;
    }
    s.iter().try_fold(0u64, |x, &c| {
        if !c.is_ascii_digit() {
            return None;
        }
        x.checked_mul(10)?.checked_add(u64::from(c - b'0'))
    })
}
fn compute(x: u64) -> Option<u64> {
    #[cfg(add)]
    {
        (x < u64::MAX).then(|| x + 1)
    }
    #[cfg(square)]
    {
        (x <= u64::from(u32::MAX)).then(|| x * x)
    }
    #[cfg(affine)]
    {
        (10..=100).contains(&x).then(|| (x - 10) * 2)
    }
}
fn run() -> i32 {
    let mut args = std::env::args_os();
    args.next();
    let Some(arg) = args.next() else {
        return 2;
    };
    if args.next().is_some() {
        return 2;
    }
    let Some(mut x) = parse(arg.as_os_str().as_bytes()).and_then(compute) else {
        return 2;
    };
    let mut buf = [0; 32];
    let mut i = buf.len() - 1;
    buf[i] = b'\n';
    loop {
        i -= 1;
        buf[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    match std::io::stdout().lock().write(&buf[i..]) {
        Ok(n) if n == buf.len() - i => 0,
        _ => 1,
    }
}
fn main() {
    std::process::exit(run());
}
