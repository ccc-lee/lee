# Boots on QEMU `virt` (-bios none) in machine mode: prints over the
# 16550 UART, takes three CLINT timer interrupts and an ecall trap, then
# powers off through the test device. The same devices and addresses as
# lib/Models/Platform.rue (uartAddr, mtime, mtimecmp).
# expect: boot
# expect: tick 1
# expect: tick 2
# expect: tick 3
# expect: ecall 11
# expect: halt
  .equ UART, 0x10000000
  .equ MTIMECMP, 0x2004000
  .equ MTIME, 0x200bff8
  .equ TEST, 0x100000
  .equ PERIOD, 100000

  .section .text.init
  .globl _start
_start:
  la sp, stack_top
  la a0, s_boot
  call puts
  la t0, trap
  csrw mtvec, t0
  call arm
  li t0, 0x80              # MTIE
  csrw mie, t0
  csrsi mstatus, 8         # MIE
wait:
  la t0, ticks
  ld t1, 0(t0)
  li t2, 3
  blt t1, t2, wait
  csrci mstatus, 8
  ecall                    # cause 11: ecall from machine mode
  la a0, s_halt
  call puts
  li t0, TEST
  li t1, 0x5555
  sw t1, 0(t0)
1: j 1b

# mtimecmp := mtime + PERIOD
arm:
  li t0, MTIME
  ld t1, 0(t0)
  li t2, PERIOD
  add t1, t1, t2
  li t0, MTIMECMP
  sd t1, 0(t0)
  ret

  .align 2
trap:
  addi sp, sp, -32
  sd ra, 0(sp)
  sd a0, 8(sp)
  sd t0, 16(sp)
  sd t1, 24(sp)
  csrr t0, mcause
  bltz t0, timer
  # a synchronous trap: print its cause, step over the instruction
  la a0, s_ecall
  call puts
  csrr a0, mcause
  call putd
  csrr t0, mepc
  addi t0, t0, 4
  csrw mepc, t0
  j done
timer:
  la t0, ticks
  ld t1, 0(t0)
  addi t1, t1, 1
  sd t1, 0(t0)
  la a0, s_tick
  call puts
  la t0, ticks
  ld a0, 0(t0)
  call putd
  call arm
done:
  ld ra, 0(sp)
  ld a0, 8(sp)
  ld t0, 16(sp)
  ld t1, 24(sp)
  addi sp, sp, 32
  mret

# print the string at a0
puts:
  li t0, UART
1:
  lbu t1, 0(a0)
  beqz t1, 2f
  sb t1, 0(t0)
  addi a0, a0, 1
  j 1b
2: ret

# print a0 (below 100) in decimal and a newline
putd:
  li t0, UART
  li t1, 10
  blt a0, t1, 1f
  divu t2, a0, t1
  addi t2, t2, 48
  sb t2, 0(t0)
  remu a0, a0, t1
1:
  addi a0, a0, 48
  sb a0, 0(t0)
  li t1, 10
  sb t1, 0(t0)
  ret

  .data
s_boot: .asciz "boot\n"
s_tick: .asciz "tick "
s_ecall: .asciz "ecall "
s_halt: .asciz "halt\n"
  .align 3
ticks: .dword 0
  .bss
  .align 4
  .space 4096
stack_top:
