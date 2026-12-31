//! Independent safe-Rust ELF64 x86-64 header and program-header invariant
//! checker shared by `niyam-proof` and `niyam-cli` direct ELF profiles.
//! Checks magic, class, endianness, machine type, entry placement inside an
//! executable non-writable load segment, declared file/memory extents,
//! non-executable `PT_GNU_STACK`, and per-profile byte budgets.
use super::err;
use niyam_syntax::Diagnostic;

/// Fixed ELF64 file header size in bytes.
///
/// Topic: ELF64 layout validation
pub const ELF64_HEADER_SIZE: usize = 64;

/// Fixed ELF64 program header entry size in bytes.
///
/// Topic: ELF64 layout validation
pub const ELF64_PHDR_SIZE: usize = 56;

/// Expected entry point and code start offset for direct Niyam ELF64 images
/// (`64`-byte ELF header + two `56`-byte program headers).
///
/// Topic: ELF64 layout validation
pub const DIRECT_ELF_ENTRY: u64 = (ELF64_HEADER_SIZE + 2 * ELF64_PHDR_SIZE) as u64;

/// ELF `ET_DYN` object type for position-independent direct executables.
///
/// Topic: ELF64 layout validation
const ET_DYN: u16 = 3;

/// ELF `EM_X86_64` architecture machine identifier.
///
/// Topic: ELF64 layout validation
const EM_X86_64: u16 = 62;

/// ELF `PT_LOAD` loadable segment type.
///
/// Topic: ELF64 layout validation
const PT_LOAD: u32 = 1;

/// ELF `PT_GNU_STACK` stack permission descriptor type.
///
/// Topic: ELF64 layout validation
const PT_GNU_STACK: u32 = 0x6474_e551;

/// Segment execute permission bit (`PF_X`).
///
/// Topic: ELF64 layout validation
const PF_X: u32 = 1;

/// Segment write permission bit (`PF_W`).
///
/// Topic: ELF64 layout validation
const PF_W: u32 = 2;

/// Segment read permission bit (`PF_R`).
///
/// Topic: ELF64 layout validation
const PF_R: u32 = 4;

/// Validated structural metadata extracted from a direct ELF64 x86-64 image.
///
/// Topic: ELF64 layout validation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64Layout {
    pub file_size: usize,
    pub entry: u64,
    pub phnum: u16,
    pub load_filesz: u64,
    pub load_memsz: u64,
    pub code_start: usize,
}

/// Read an unsigned 16-bit little-endian integer from `bytes` at `offset`;
/// called by `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn read_u16(bytes: &[u8], offset: usize) -> Result<u16, Diagnostic> {
    let end = offset
        .checked_add(2)
        .ok_or_else(|| err("E_ELF_LAYOUT", "ELF header offset overflow"))?;
    let slice = bytes
        .get(offset..end)
        .ok_or_else(|| err("E_ELF_LAYOUT", "truncated ELF64 field"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

/// Read an unsigned 32-bit little-endian integer from `bytes` at `offset`;
/// called by `validate_direct_elf64` and `parse_phdr`.
///
/// Topic: ELF64 layout validation
fn read_u32(bytes: &[u8], offset: usize) -> Result<u32, Diagnostic> {
    let end = offset
        .checked_add(4)
        .ok_or_else(|| err("E_ELF_LAYOUT", "ELF header offset overflow"))?;
    let slice = bytes
        .get(offset..end)
        .ok_or_else(|| err("E_ELF_LAYOUT", "truncated ELF64 field"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Read an unsigned 64-bit little-endian integer from `bytes` at `offset`;
/// called by `validate_direct_elf64` and `parse_phdr`.
///
/// Topic: ELF64 layout validation
fn read_u64(bytes: &[u8], offset: usize) -> Result<u64, Diagnostic> {
    let end = offset
        .checked_add(8)
        .ok_or_else(|| err("E_ELF_LAYOUT", "ELF header offset overflow"))?;
    let slice = bytes
        .get(offset..end)
        .ok_or_else(|| err("E_ELF_LAYOUT", "truncated ELF64 field"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

/// Parsed fields of a single ELF64 program header entry.
///
/// Topic: ELF64 layout validation
struct Phdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

/// Parse one 56-byte ELF64 program header entry at byte offset `base`;
/// called by `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn parse_phdr(bytes: &[u8], base: usize) -> Result<Phdr, Diagnostic> {
    Ok(Phdr {
        p_type: read_u32(bytes, base)?,
        p_flags: read_u32(bytes, base + 4)?,
        p_offset: read_u64(bytes, base + 8)?,
        p_vaddr: read_u64(bytes, base + 16)?,
        p_paddr: read_u64(bytes, base + 24)?,
        p_filesz: read_u64(bytes, base + 32)?,
        p_memsz: read_u64(bytes, base + 40)?,
        p_align: read_u64(bytes, base + 48)?,
    })
}

/// Parsed table-offset, flag, and count fields from bytes `32..64` of an ELF64
/// file header.
///
/// Topic: ELF64 layout validation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HeaderTableFields {
    e_phoff: u64,
    e_shoff: u64,
    e_flags: u32,
    e_ehsize: u16,
    e_phentsize: u16,
    e_phnum: u16,
    e_shentsize: u16,
    e_shnum: u16,
    e_shstrndx: u16,
}

/// Expected ELF64 header table offsets, flags, and counts for a direct Niyam
/// image with two program headers and no section table.
///
/// Topic: ELF64 layout validation
const EXPECTED_HEADER_TABLE: HeaderTableFields = HeaderTableFields {
    e_phoff: ELF64_HEADER_SIZE as u64,
    e_shoff: 0,
    e_flags: 0,
    e_ehsize: ELF64_HEADER_SIZE as u16,
    e_phentsize: ELF64_PHDR_SIZE as u16,
    e_phnum: 2,
    e_shentsize: 0,
    e_shnum: 0,
    e_shstrndx: 0,
};

/// Expected trailing `e_ident[6..16]` bytes (ELF version 1, System V OSABI 0,
/// and eight zero padding bytes).
///
/// Topic: ELF64 layout validation
const EXPECTED_IDENT_TAIL: [u8; 10] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0];

/// Accumulated program-header invariants observed while scanning a direct ELF64
/// image; threaded through `validate_phdr_entry` by `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
#[derive(Default)]
struct PhdrScan {
    load_layout: Option<(u64, u64)>,
    gnu_stack_seen: bool,
    entry_in_exec: bool,
}

/// Validate the minimum 64-byte header length and 16-byte `e_ident` prefix
/// (magic, ELFCLASS64, little-endian, version, OSABI, and zero padding);
/// called by `validate_header` alongside `validate_elf_header_fields`.
///
/// Topic: ELF64 layout validation
fn validate_elf_ident(bytes: &[u8]) -> Result<(), Diagnostic> {
    if bytes.len() < ELF64_HEADER_SIZE {
        return Err(err(
            "E_ELF_LAYOUT",
            "image smaller than 64-byte ELF64 header",
        ));
    }
    if &bytes[0..4] != b"\x7fELF" {
        return Err(err("E_ELF_LAYOUT", "invalid ELF magic bytes"));
    }
    if bytes[4] != 2 {
        return Err(err("E_ELF_LAYOUT", "ELF class must be ELFCLASS64 (2)"));
    }
    if bytes[5] != 1 {
        return Err(err(
            "E_ELF_LAYOUT",
            "ELF data encoding must be little-endian (1)",
        ));
    }
    if bytes[6..16] != EXPECTED_IDENT_TAIL {
        return Err(err(
            "E_ELF_LAYOUT",
            "invalid ELF identification version, OSABI, or padding",
        ));
    }
    Ok(())
}

/// Validate the ELF object type (`ET_DYN`), machine (`EM_X86_64`), and header
/// version (`1`); called by `validate_elf_header_fields` alongside
/// `parse_header_table`.
///
/// Topic: ELF64 layout validation
fn validate_elf_machine(bytes: &[u8]) -> Result<(), Diagnostic> {
    if read_u16(bytes, 16)? != ET_DYN {
        return Err(err("E_ELF_LAYOUT", "direct ELF type must be ET_DYN (3)"));
    }
    if read_u16(bytes, 18)? != EM_X86_64 {
        return Err(err(
            "E_ELF_LAYOUT",
            "direct ELF machine must be EM_X86_64 (62)",
        ));
    }
    if read_u32(bytes, 20)? != 1 {
        return Err(err("E_ELF_LAYOUT", "ELF header version must be 1"));
    }
    Ok(())
}

/// Parse bytes `32..64` of the ELF64 header into `HeaderTableFields`; called by
/// `validate_elf_header_fields` and related to `parse_phdr`.
///
/// Topic: ELF64 layout validation
fn parse_header_table(bytes: &[u8]) -> Result<HeaderTableFields, Diagnostic> {
    Ok(HeaderTableFields {
        e_phoff: read_u64(bytes, 32)?,
        e_shoff: read_u64(bytes, 40)?,
        e_flags: read_u32(bytes, 48)?,
        e_ehsize: read_u16(bytes, 52)?,
        e_phentsize: read_u16(bytes, 54)?,
        e_phnum: read_u16(bytes, 56)?,
        e_shentsize: read_u16(bytes, 58)?,
        e_shnum: read_u16(bytes, 60)?,
        e_shstrndx: read_u16(bytes, 62)?,
    })
}

/// Validate ELF64 machine metadata and header table offsets, flags, and counts
/// after `validate_elf_ident`, returning `(e_entry, e_phoff, e_phnum)`; called
/// by `validate_header`.
///
/// Topic: ELF64 layout validation
fn validate_elf_header_fields(bytes: &[u8]) -> Result<(u64, usize, u16), Diagnostic> {
    validate_elf_machine(bytes)?;
    let e_entry = read_u64(bytes, 24)?;
    let table = parse_header_table(bytes)?;
    if table != EXPECTED_HEADER_TABLE {
        return Err(err(
            "E_ELF_LAYOUT",
            "unexpected ELF64 header table offsets, flags, or counts",
        ));
    }
    Ok((e_entry, ELF64_HEADER_SIZE, table.e_phnum))
}

/// Validate the 64-byte ELF64 file header for a direct Linux x86-64 image and
/// return `(e_entry, e_phoff, e_phnum)`; called by `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn validate_header(bytes: &[u8]) -> Result<(u64, usize, u16), Diagnostic> {
    validate_elf_ident(bytes)?;
    validate_elf_header_fields(bytes)
}

/// Compute the byte offset immediately after the program header table with
/// checked arithmetic; called by `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn phdr_table_end(phoff: usize, phnum: u16) -> Result<usize, Diagnostic> {
    let ph_bytes = usize::from(phnum)
        .checked_mul(ELF64_PHDR_SIZE)
        .ok_or_else(|| err("E_ELF_LAYOUT", "program header table size overflow"))?;
    phoff
        .checked_add(ph_bytes)
        .ok_or_else(|| err("E_ELF_LAYOUT", "program header end overflow"))
}

/// Reject unknown permission bits or simultaneous write+execute (`W^X`) flags
/// on any ELF64 program header; called by `validate_phdr_entry`.
///
/// Topic: ELF64 layout validation
fn check_segment_flags(flags: u32) -> Result<(), Diagnostic> {
    if (flags & !(PF_R | PF_W | PF_X)) != 0 {
        return Err(err("E_ELF_LAYOUT", "unknown ELF64 segment permission bits"));
    }
    if (flags & (PF_W | PF_X)) == (PF_W | PF_X) {
        return Err(err(
            "E_ELF_LAYOUT",
            "writable and executable segment violates W^X invariant",
        ));
    }
    Ok(())
}

/// Validate the single `PT_LOAD` executable segment for a direct Niyam image,
/// record its `(filesz, memsz)` in `load_layout`, and return whether `e_entry`
/// falls within the executable payload; called by `validate_phdr_entry`.
///
/// Topic: ELF64 layout validation
fn validate_load_phdr(
    ph: &Phdr,
    file_size_u64: u64,
    e_entry: u64,
    header_end: usize,
    load_layout: &mut Option<(u64, u64)>,
) -> Result<bool, Diagnostic> {
    if load_layout.is_some() {
        return Err(err(
            "E_ELF_LAYOUT",
            "direct ELF64 image must contain exactly one PT_LOAD segment",
        ));
    }
    if ph.p_flags != (PF_R | PF_X) {
        return Err(err(
            "E_ELF_LAYOUT",
            "PT_LOAD segment must have PF_R|PF_X permissions",
        ));
    }
    if (ph.p_offset, ph.p_vaddr, ph.p_paddr) != (0, 0, 0) {
        return Err(err(
            "E_ELF_LAYOUT",
            "PT_LOAD segment must map from offset and vaddr 0",
        ));
    }
    if (ph.p_filesz, ph.p_memsz) != (file_size_u64, file_size_u64) {
        return Err(err(
            "E_ELF_LAYOUT",
            "PT_LOAD file/memory lengths do not match image size",
        ));
    }
    let file_end = ph
        .p_offset
        .checked_add(ph.p_filesz)
        .ok_or_else(|| err("E_ELF_LAYOUT", "PT_LOAD file extent overflow"))?;
    let mem_end = ph
        .p_vaddr
        .checked_add(ph.p_memsz)
        .ok_or_else(|| err("E_ELF_LAYOUT", "PT_LOAD virtual extent overflow"))?;
    if file_end > file_size_u64
        || ph.p_align != 4096
        || ph.p_offset % ph.p_align != ph.p_vaddr % ph.p_align
    {
        return Err(err("E_ELF_LAYOUT", "invalid PT_LOAD extent or alignment"));
    }
    *load_layout = Some((ph.p_filesz, ph.p_memsz));
    let exec_end = mem_end.min(file_end);
    Ok((header_end as u64..exec_end).contains(&e_entry))
}

/// Validate the single non-executable `PT_GNU_STACK` segment metadata and mark
/// it seen; called by `validate_phdr_entry` alongside `validate_load_phdr`.
///
/// Topic: ELF64 layout validation
fn validate_gnu_stack_phdr(ph: &Phdr, gnu_stack_seen: &mut bool) -> Result<(), Diagnostic> {
    if *gnu_stack_seen {
        return Err(err("E_ELF_LAYOUT", "duplicate PT_GNU_STACK segment"));
    }
    if ph.p_flags != (PF_R | PF_W) {
        return Err(err(
            "E_ELF_LAYOUT",
            "PT_GNU_STACK must be non-executable PF_R|PF_W",
        ));
    }
    if (
        ph.p_offset,
        ph.p_vaddr,
        ph.p_paddr,
        ph.p_filesz,
        ph.p_memsz,
        ph.p_align,
    ) != (0, 0, 0, 0, 0, 16)
    {
        return Err(err("E_ELF_LAYOUT", "malformed PT_GNU_STACK metadata"));
    }
    *gnu_stack_seen = true;
    Ok(())
}

/// Parse and validate one program header entry at byte offset `base`, updating
/// `scan`; called in the program-header loop of `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn validate_phdr_entry(
    bytes: &[u8],
    base: usize,
    file_size_u64: u64,
    e_entry: u64,
    header_end: usize,
    scan: &mut PhdrScan,
) -> Result<(), Diagnostic> {
    let ph = parse_phdr(bytes, base)?;
    check_segment_flags(ph.p_flags)?;
    match ph.p_type {
        PT_LOAD => {
            scan.entry_in_exec |= validate_load_phdr(
                &ph,
                file_size_u64,
                e_entry,
                header_end,
                &mut scan.load_layout,
            )?;
        }
        PT_GNU_STACK => {
            validate_gnu_stack_phdr(&ph, &mut scan.gnu_stack_seen)?;
        }
        _ => {
            return Err(err(
                "E_ELF_LAYOUT",
                "unsupported segment type in direct ELF64 image",
            ));
        }
    }
    Ok(())
}

/// Verify that the completed program-header scan saw `PT_LOAD`, non-executable
/// `PT_GNU_STACK`, and an entry point matching `DIRECT_ELF_ENTRY`; called by
/// `validate_direct_elf64`.
///
/// Topic: ELF64 layout validation
fn finalize_phdr_scan(scan: PhdrScan, e_entry: u64) -> Result<(u64, u64), Diagnostic> {
    let Some(load_sizes) = scan.load_layout else {
        return Err(err("E_ELF_LAYOUT", "missing PT_LOAD segment"));
    };
    if !scan.gnu_stack_seen {
        return Err(err("E_ELF_LAYOUT", "missing non-executable PT_GNU_STACK"));
    }
    if !scan.entry_in_exec || e_entry != DIRECT_ELF_ENTRY {
        return Err(err(
            "E_ELF_LAYOUT",
            "entry point must match direct executable code start inside PT_LOAD",
        ));
    }
    Ok(load_sizes)
}

/// Independently validate all ELF64 x86-64 header, segment, W^X, entry-point,
/// and per-profile byte-budget invariants on a direct Niyam executable image.
/// Shared across `niyam-proof` and `niyam-cli` direct ELF build/verify paths.
///
/// Topic: ELF64 layout validation
pub fn validate_direct_elf64(bytes: &[u8], max_bytes: u64) -> Result<Elf64Layout, Diagnostic> {
    let file_size_u64 = bytes.len() as u64;
    if file_size_u64 > max_bytes {
        return Err(err(
            "E_BINARY_BUDGET",
            "executable exceeds declared byte budget",
        ));
    }
    let (e_entry, phoff, phnum) = validate_header(bytes)?;
    let header_end = phdr_table_end(phoff, phnum)?;
    if bytes.len() <= header_end {
        return Err(err(
            "E_ELF_LAYOUT",
            "ELF64 image contains no executable payload after headers",
        ));
    }
    let mut scan = PhdrScan::default();
    for index in 0..usize::from(phnum) {
        let base = phoff
            .checked_add(index * ELF64_PHDR_SIZE)
            .ok_or_else(|| err("E_ELF_LAYOUT", "program header offset overflow"))?;
        validate_phdr_entry(bytes, base, file_size_u64, e_entry, header_end, &mut scan)?;
    }
    let (load_filesz, load_memsz) = finalize_phdr_scan(scan, e_entry)?;
    Ok(Elf64Layout {
        file_size: bytes.len(),
        entry: e_entry,
        phnum,
        load_filesz,
        load_memsz,
        code_start: header_end,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a minimal syntactically valid direct ELF64 image with the given
    /// payload bytes for testing layout invariants.
    ///
    /// Topic: tests
    fn sample_elf(code: &[u8]) -> Vec<u8> {
        let size = DIRECT_ELF_ENTRY + code.len() as u64;
        let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        out.extend_from_slice(&ET_DYN.to_le_bytes());
        out.extend_from_slice(&EM_X86_64.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&DIRECT_ELF_ENTRY.to_le_bytes());
        out.extend_from_slice(&(ELF64_HEADER_SIZE as u64).to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&(ELF64_HEADER_SIZE as u16).to_le_bytes());
        out.extend_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
        out.extend_from_slice(&2u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        // PT_LOAD: RX
        out.extend_from_slice(&PT_LOAD.to_le_bytes());
        out.extend_from_slice(&(PF_R | PF_X).to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
        out.extend_from_slice(&size.to_le_bytes());
        out.extend_from_slice(&size.to_le_bytes());
        out.extend_from_slice(&4096u64.to_le_bytes());
        // PT_GNU_STACK: RW (non-executable)
        out.extend_from_slice(&PT_GNU_STACK.to_le_bytes());
        out.extend_from_slice(&(PF_R | PF_W).to_le_bytes());
        for _ in 0..5 {
            out.extend_from_slice(&0u64.to_le_bytes());
        }
        out.extend_from_slice(&16u64.to_le_bytes());
        out.extend_from_slice(code);
        out
    }

    /// Verify `validate_direct_elf64` accepts valid images and fails closed on
    /// every header, segment, W^X, entry-point, and budget violation.
    ///
    /// Topic: tests
    #[test]
    fn elf64_validator_enforces_headers_segments_wx_and_budget() {
        let valid = sample_elf(&[0xc3]);
        let layout = validate_direct_elf64(&valid, 512).unwrap();
        assert_eq!(layout.file_size, 177);
        assert_eq!(layout.entry, 176);
        assert_eq!(layout.phnum, 2);
        assert_eq!(layout.load_filesz, 177);
        assert_eq!(layout.load_memsz, 177);
        assert_eq!(layout.code_start, 176);

        assert_eq!(
            validate_direct_elf64(&valid, 176).unwrap_err().code,
            "E_BINARY_BUDGET"
        );
        assert_eq!(
            validate_direct_elf64(&valid[..63], 512).unwrap_err().code,
            "E_ELF_LAYOUT"
        );
        assert_eq!(
            validate_direct_elf64(&valid[..176], 512).unwrap_err().code,
            "E_ELF_LAYOUT"
        );

        let mutations: &[(&str, usize, &[u8])] = &[
            ("bad magic", 0, &[0x00]),
            ("32-bit class", 4, &[1]),
            ("big-endian data", 5, &[2]),
            ("bad ident version", 6, &[2]),
            ("nonzero OSABI", 7, &[3]),
            ("nonzero ident pad", 15, &[1]),
            ("ET_EXEC type", 16, &2u16.to_le_bytes()),
            ("EM_AARCH64 machine", 18, &183u16.to_le_bytes()),
            ("bad e_version", 20, &2u32.to_le_bytes()),
            ("entry before code", 24, &64u64.to_le_bytes()),
            ("entry past EOF", 24, &177u64.to_le_bytes()),
            ("bad e_phoff", 32, &65u64.to_le_bytes()),
            ("nonzero e_shoff", 40, &1u64.to_le_bytes()),
            (
                "WX PT_LOAD segment",
                68,
                &(PF_R | PF_W | PF_X).to_le_bytes(),
            ),
            ("RW-only PT_LOAD", 68, &(PF_R | PF_W).to_le_bytes()),
            ("wrong p_filesz", 96, &176u64.to_le_bytes()),
            ("wrong p_memsz", 104, &200u64.to_le_bytes()),
            ("wrong p_align", 112, &16u64.to_le_bytes()),
            ("PT_INTERP replacing stack", 120, &3u32.to_le_bytes()),
            (
                "executable PT_GNU_STACK",
                124,
                &(PF_R | PF_W | PF_X).to_le_bytes(),
            ),
        ];
        for (label, offset, patch) in mutations {
            let mut mutated = valid.clone();
            mutated[*offset..*offset + patch.len()].copy_from_slice(patch);
            let diag = validate_direct_elf64(&mutated, 512).unwrap_err();
            assert_eq!(diag.code, "E_ELF_LAYOUT", "mutation={label}");
        }
    }
}
