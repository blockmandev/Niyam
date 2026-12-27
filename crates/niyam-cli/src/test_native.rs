//! Test-only native executable fixture helpers. Parallel subprocess creation
//! can transiently inherit a CLOEXEC write descriptor until the child execs.
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Output},
};

pub(crate) fn install(path: &Path, bytes: &[u8]) {
    // Publish a new inode; never overwrite an executable that may be running.
    let next = path.with_extension("next");
    fs::write(&next, bytes).unwrap();
    fs::set_permissions(&next, fs::Permissions::from_mode(0o700)).unwrap();
    fs::rename(next, path).unwrap();
}

pub(crate) fn execute(command: &mut Command) -> Output {
    // Retry only the specific host exec error, never a program exit status,
    // invalid output, other I/O error, or a failed proof.
    for attempt in 0..=20 {
        match command.output() {
            Ok(out) => return out,
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy && attempt < 20 => {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            Err(e) => panic!("native exec failed: {e}"),
        }
    }
    unreachable!("bounded retry loop returns on final attempt")
}
