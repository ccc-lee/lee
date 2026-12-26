#ifndef LEE_FREE_SETJMP_H
#define LEE_FREE_SETJMP_H
/* ra, sp, s0–s11, fs0–fs11 */
typedef long jmp_buf[26];
int setjmp(jmp_buf env) __attribute__((returns_twice));
void longjmp(jmp_buf env, int v) __attribute__((noreturn));
#endif
