# Integer, multiply, word and atomic instructions; position independent so
# the same words run at 0 in the Lee model and at 0x80000000 on Spike.
  .section .text.init
  .globl _start
_start:
  li x1, 5
  li x2, -7
  add x3, x1, x2
  sub x4, x1, x2
  sll x5, x2, x1
  srl x6, x2, x1
  sra x7, x2, x1
  slt x8, x2, x1
  sltu x9, x2, x1
  xor x10, x1, x2
  or x11, x1, x2
  and x12, x1, x2
  addiw x13, x2, 2047
  sllw x14, x2, x1
  srlw x15, x2, x1
  sraw x16, x2, x1
  mul x17, x2, x2
  mulh x18, x2, x4
  mulhu x19, x2, x4
  mulhsu x20, x2, x4
  div x21, x2, x1
  rem x22, x2, x1
  divu x23, x2, x1
  remuw x24, x2, x1
  divw x25, x2, x1
  lui x26, 0x80000
  auipc x27, 0
  sub x27, x27, x27
  # memory, at a pc-relative scratch area
  auipc x28, 0
  addi x28, x28, 1024
  sd x2, 0(x28)
  lw x29, 0(x28)
  lbu x30, 7(x28)
  amoadd.d x31, x1, (x28)
  ld x5, 0(x28)
  lr.d x6, (x28)
  addi x6, x6, 100
  sc.d x7, x6, (x28)
  ld x8, 0(x28)
  amoswap.w x9, x1, (x28)
  lh x10, 2(x28)
  beq x1, x1, 1f
  li x11, 99
1:
  jal x12, 2f
2:
  sub x12, x12, x27
  auipc x13, 0
  sub x12, x13, x12
# done: tell Spike to stop (the model runs out of fuel in the loop)
# addr: x13 x28 x31
  la t6, tohost
  li t5, 1
  sd t5, 0(t6)
3: j 3b

  .section .tohost, "aw"
  .align 3
  .globl tohost
tohost: .dword 0
  .globl fromhost
fromhost: .dword 0
