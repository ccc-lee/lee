# Supervisor and user mode with Sv39 paging. On Spike a machine-mode
# prelude opens PMP, delegates user ecall and page faults, and mrets to
# `kernel`; the model starts at `kernel` in supervisor mode.
# entry: kernel
# addr: x8 x16 x31
  .section .text.init
  .globl _start
_start:
  li t0, -1
  csrw pmpaddr0, t0
  li t0, 0x1f
  csrw pmpcfg0, t0
  li t0, 0xb100
  csrw medeleg, t0
  li t0, 0x800
  csrs mstatus, t0
  la t0, kernel
  csrw mepc, t0
  li t0, 0
  mret

kernel:
  la s0, root
  auipc s1, 0
  srli s1, s1, 30          # the gigapage holding the code (0 or 2)
  slli t1, s1, 28
  ori t1, t1, 0xcf         # V R W X A D: identity, supervisor only
  slli t2, s1, 3
  add t2, s0, t2
  sd t1, 0(t2)
  ori t1, t1, 0x10         # the same frames, one gigapage up, for the user
  sd t1, 8(t2)
  srli t1, s0, 12
  li t2, 8
  slli t2, t2, 60
  or t1, t1, t2
  csrw satp, t1
  la t1, handler
  csrw stvec, t1
  la t1, user
  li t2, 1
  slli t2, t2, 30
  add t1, t1, t2
  csrw sepc, t1
  li t1, 0
  li t2, 0
  li s1, 0
  sret

user:
  li a0, 6
  li a1, 7
  mul a2, a0, a1
  la a3, udata
  sd a2, 0(a3)
  ld a4, 0(a3)
  addi a4, a4, 1
  li a3, 0
  ecall

handler:
  csrr a5, scause
  csrr a6, sepc
  csrr a7, stval
  csrr s2, sstatus
  andi s2, s2, 0x122       # SIE, SPIE, SPP
  la s3, udata
  ld s4, 0(s3)
  li s3, 0
  la t6, tohost
  li t5, 1
  sd t5, 0(t6)
1: j 1b

  .align 3
udata: .dword 0
  .align 12
root: .zero 4096

  .section .tohost, "aw"
  .align 3
  .globl tohost
tohost: .dword 0
  .globl fromhost
fromhost: .dword 0
