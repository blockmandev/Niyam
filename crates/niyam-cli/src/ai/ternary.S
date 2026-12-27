// Authoring source for the embedded, position-independent Linux x86-64 template.
// No assembler/linker is invoked by niyam. Metadata is appended by the emitter.
// stdin = signed i8 activations, then packed weights (32-byte planar blocks).
// stdout = rows signed little-endian i32 results.
// Mode: 0 scalar, 1 AVX2 required, 2 auto with CPUID/XGETBV fallback.
.intel_syntax noprefix
.text
.global _start
_start:
    cmp qword ptr [rsp], 1
    jne fail
    mov r14d, [rip+mode]
    test r14d,r14d
    jz selected
    xor eax,eax
    cpuid
    cmp eax,7
    jb unavailable
    mov eax,1
    cpuid
    and ecx,0x18000000
    cmp ecx,0x18000000
    jne unavailable
    xor ecx,ecx
    xgetbv
    and eax,6
    cmp eax,6
    jne unavailable
    mov eax,7
    xor ecx,ecx
    cpuid
    test ebx,32
    jz unavailable
    mov r14d,1
    jmp selected
unavailable:
    cmp r14d,1
    je fail
    xor r14d,r14d
selected:
    // Fixed bounded mapping: input and output regions.
    mov eax,9
    xor edi,edi
    mov esi,[rip+total]
    mov edx,3
    mov r10d,0x22
    mov r8,-1
    xor r9d,r9d
    syscall
    cmp rax,-4095
    jae fail
    mov r15,rax
    mov rsi,rax
    mov r12d,[rip+inputsize]
read_loop:
    xor eax,eax
    xor edi,edi
    mov rdx,r12
    syscall
    cmp rax,-4
    je read_loop
    test rax,rax
    jle fail
    add rsi,rax
    sub r12,rax
    jnz read_loop
    // Require EOF; the first output byte is safe temporary scratch.
    mov edx,1
eof_loop:
    xor eax,eax
    xor edi,edi
    syscall
    cmp rax,-4
    je eof_loop
    test rax,rax
    jne fail
    mov r13,rsi
    // Before computing, reject any trit code 3 in packed storage.
    mov eax,[rip+cols]
    lea rsi,[r15+rax]
    mov ecx,[rip+packed]
    shr ecx,3
    movabs rdx,0x5555555555555555
validate:
    mov rax,[rsi]
    mov r8,rax
    shr r8,1
    and r8,rax
    test r8,rdx
    jnz fail
    add rsi,8
    dec ecx
    jnz validate
    mov r12d,[rip+repeats]
    test r14d,r14d
    jnz avx_init
scalar_repeat:
    mov eax,[rip+cols]
    lea rsi,[r15+rax]
    mov rdi,r13
    mov ebx,[rip+rows]
scalar_row:
    xor ebp,ebp
    mov r9,r15
    mov r8d,[rip+blocks]
scalar_block:
    mov r10d,32
scalar_cell:
    movzx eax,byte ptr [rsi]
    // Decode c in 0..2 into weight c-1, exact signed multiplication.
    .irp off,0,32,64,96
    mov ecx,eax
    and ecx,3
    dec ecx
    movsx edx,byte ptr [r9+\off]
    imul ecx,edx
    add ebp,ecx
    shr eax,2
    .endr
    inc rsi
    inc r9
    dec r10d
    jnz scalar_cell
    add r9,96
    dec r8d
    jnz scalar_block
    mov [rdi],ebp
    add rdi,4
    dec ebx
    jnz scalar_row
    dec r12d
    jnz scalar_repeat
    jmp output
avx_init:
    mov eax,3
    vmovd xmm2,eax
    vpbroadcastb ymm2,xmm2
    mov eax,1
    vmovd xmm3,eax
    vpbroadcastb ymm3,xmm3
    vmovd xmm4,eax
    vpbroadcastw ymm4,xmm4
avx_repeat:
    mov eax,[rip+cols]
    lea rsi,[r15+rax]
    mov rdi,r13
    mov ebx,[rip+rows]
avx_row:
    vpxor ymm0,ymm0,ymm0
    mov r9,r15
    mov r8d,[rip+blocks]
avx_block:
    vmovdqu ymm1,[rsi]
    .irp off,0,32,64,96
    vpand ymm5,ymm1,ymm2
    vmovdqu ymm6,[r9+\off]
    // PMADDUBSW operates on unsigned codes 0..2 and signed i8.
    // Subtract the activation pair to get (c-1)*a, no saturation.
    vpmaddubsw ymm5,ymm5,ymm6
    vpmaddubsw ymm7,ymm3,ymm6
    vpsubw ymm5,ymm5,ymm7
    vpmaddwd ymm5,ymm5,ymm4
    vpaddd ymm0,ymm0,ymm5
    vpsrlw ymm1,ymm1,2
    .endr
    add rsi,32
    sub r9,-128
    dec r8d
    jnz avx_block
    vextracti128 xmm1,ymm0,1
    vpaddd xmm0,xmm0,xmm1
    vphaddd xmm0,xmm0,xmm0
    vphaddd xmm0,xmm0,xmm0
    vmovd [rdi],xmm0
    add rdi,4
    dec ebx
    jnz avx_row
    dec r12d
    jnz avx_repeat
    vzeroupper
output:
    mov rsi,r13
    mov r12d,[rip+outsize]
write_loop:
    mov eax,1
    mov edi,1
    mov rdx,r12
    syscall
    cmp rax,-4
    je write_loop
    test rax,rax
    jle fail
    add rsi,rax
    sub r12,rax
    jnz write_loop
    mov eax,11
    mov rdi,r15
    mov esi,[rip+total]
    syscall
    test rax,rax
    jne fail
    xor edi,edi
    jmp exit
fail:
    mov edi,2
exit:
    mov eax,60
    syscall
// Keep this final table in order, 36 bytes; emitter patches all 9 u32s.
mode: .long 0
rows: .long 0
cols: .long 0
blocks: .long 0
repeats: .long 0
packed: .long 0
inputsize: .long 0
outsize: .long 0
total: .long 0
