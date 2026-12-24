# Machine-mode trap entry for Lee programs on QEMU `virt`. Interrupts are
# only enabled inside `lee_virt_timer`'s wait loop (sys.c), never while
# Lee code runs, so the runtime is never re-entered mid-operation: the
# entry saves the caller-saved registers on the current stack, calls
# `lee_virt_trap(mcause, mepc)` and returns with `mret`.
  .section .text
  .globl lee_trap_entry
  .align 4
lee_trap_entry:
  addi sp, sp, -128
  sd ra, 0(sp)
  sd t0, 8(sp)
  sd t1, 16(sp)
  sd t2, 24(sp)
  sd t3, 32(sp)
  sd t4, 40(sp)
  sd t5, 48(sp)
  sd t6, 56(sp)
  sd a0, 64(sp)
  sd a1, 72(sp)
  sd a2, 80(sp)
  sd a3, 88(sp)
  sd a4, 96(sp)
  sd a5, 104(sp)
  sd a6, 112(sp)
  sd a7, 120(sp)
  csrr a0, mcause
  csrr a1, mepc
  call lee_virt_trap
  ld ra, 0(sp)
  ld t0, 8(sp)
  ld t1, 16(sp)
  ld t2, 24(sp)
  ld t3, 32(sp)
  ld t4, 40(sp)
  ld t5, 48(sp)
  ld t6, 56(sp)
  ld a0, 64(sp)
  ld a1, 72(sp)
  ld a2, 80(sp)
  ld a3, 88(sp)
  ld a4, 96(sp)
  ld a5, 104(sp)
  ld a6, 112(sp)
  ld a7, 120(sp)
  addi sp, sp, 128
  mret

# The trap entry for user tasks (`lee_virt_run_user` in sys.c). mscratch
# holds the top of the kernel's trap stack while a task runs: swap it
# with the task's sp, save all 31 registers in a frame there, call
# `lee_user_trap(frame, mcause, mepc)`, which may replace the frame with
# another task's registers and set mepc, then restore and mret.
  .globl lee_user_trap_entry
  .align 4
lee_user_trap_entry:
  csrrw sp, mscratch, sp
  addi sp, sp, -256
  sd x1, 8(sp)
  sd x3, 24(sp)
  sd x4, 32(sp)
  sd x5, 40(sp)
  sd x6, 48(sp)
  sd x7, 56(sp)
  sd x8, 64(sp)
  sd x9, 72(sp)
  sd x10, 80(sp)
  sd x11, 88(sp)
  sd x12, 96(sp)
  sd x13, 104(sp)
  sd x14, 112(sp)
  sd x15, 120(sp)
  sd x16, 128(sp)
  sd x17, 136(sp)
  sd x18, 144(sp)
  sd x19, 152(sp)
  sd x20, 160(sp)
  sd x21, 168(sp)
  sd x22, 176(sp)
  sd x23, 184(sp)
  sd x24, 192(sp)
  sd x25, 200(sp)
  sd x26, 208(sp)
  sd x27, 216(sp)
  sd x28, 224(sp)
  sd x29, 232(sp)
  sd x30, 240(sp)
  sd x31, 248(sp)
  csrr t0, mscratch
  sd t0, 16(sp)
  # the kernel's gp and tp (the task's may be anything)
  .option push
  .option norelax
  la gp, __global_pointer$
  .option pop
  la t0, lee_kernel_tp
  ld tp, 0(t0)
  mv a0, sp
  csrr a1, mcause
  csrr a2, mepc
  call lee_user_trap
  addi t0, sp, 256
  csrw mscratch, t0
  ld x1, 8(sp)
  ld x3, 24(sp)
  ld x4, 32(sp)
  ld x5, 40(sp)
  ld x6, 48(sp)
  ld x7, 56(sp)
  ld x8, 64(sp)
  ld x9, 72(sp)
  ld x10, 80(sp)
  ld x11, 88(sp)
  ld x12, 96(sp)
  ld x13, 104(sp)
  ld x14, 112(sp)
  ld x15, 120(sp)
  ld x16, 128(sp)
  ld x17, 136(sp)
  ld x18, 144(sp)
  ld x19, 152(sp)
  ld x20, 160(sp)
  ld x21, 168(sp)
  ld x22, 176(sp)
  ld x23, 184(sp)
  ld x24, 192(sp)
  ld x25, 200(sp)
  ld x26, 208(sp)
  ld x27, 216(sp)
  ld x28, 224(sp)
  ld x29, 232(sp)
  ld x30, 240(sp)
  ld x31, 248(sp)
  ld sp, 16(sp)
  mret

# Enters a task: a0 points to its 32 saved registers (x0 unused), mepc
# and mstatus.MPP are set by the caller.
  .globl lee_user_enter
lee_user_enter:
  mv t6, a0
  ld x1, 8(t6)
  ld x2, 16(t6)
  ld x3, 24(t6)
  ld x4, 32(t6)
  ld x5, 40(t6)
  ld x6, 48(t6)
  ld x7, 56(t6)
  ld x8, 64(t6)
  ld x9, 72(t6)
  ld x10, 80(t6)
  ld x11, 88(t6)
  ld x12, 96(t6)
  ld x13, 104(t6)
  ld x14, 112(t6)
  ld x15, 120(t6)
  ld x16, 128(t6)
  ld x17, 136(t6)
  ld x18, 144(t6)
  ld x19, 152(t6)
  ld x20, 160(t6)
  ld x21, 168(t6)
  ld x22, 176(t6)
  ld x23, 184(t6)
  ld x24, 192(t6)
  ld x25, 200(t6)
  ld x26, 208(t6)
  ld x27, 216(t6)
  ld x28, 224(t6)
  ld x29, 232(t6)
  ld x30, 240(t6)
  ld x31, 248(t6)
  mret
