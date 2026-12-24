# Machine-mode start for Lee programs on QEMU `virt` (-bios none).
  .section .text.init
  .globl _start
_start:
  la sp, __stack_top
  li t0, 0x6000            # mstatus.FS: the C library uses the FPU
  csrs mstatus, t0
  csrwi fcsr, 0
  la t0, __bss_start
  la t1, __bss_end
1:
  bgeu t0, t1, 2f
  sd zero, 0(t0)
  addi t0, t0, 8
  j 1b
2:
  .option push
  .option norelax
  la gp, __global_pointer$
  .option pop
  li a0, 0
  li a1, 0
  call main
  call exit
3: j 3b
