/* Linux x86-64 SysV entry, shared by both freestanding comparators. */
.global _start
.text
_start:
    mov %rsp, %rdi
    and $-16, %rsp
    call entry
    ud2
.section .note.GNU-stack,"",@progbits
