/* Freestanding C library for Lee on QEMU `virt` (no newlib): just what
   the runtime uses. Output goes to the UART; files go through the weak `_open`, `_read`,
   `_write`, `_lseek` and `_close` an operating system provides (sys.c). */
#ifndef LEE_FREE_STDIO_H
#define LEE_FREE_STDIO_H
#include <stddef.h>
#include <stdarg.h>
typedef struct LEE_FILE FILE;
extern FILE *stdin, *stdout, *stderr;
#define EOF (-1)
#define BUFSIZ 1024
#define _IOFBF 0
#define _IOLBF 1
#define _IONBF 2
int vsnprintf(char *s, size_t n, const char *fmt, va_list ap);
int snprintf(char *s, size_t n, const char *fmt, ...);
int sprintf(char *s, const char *fmt, ...);
int vfprintf(FILE *f, const char *fmt, va_list ap);
int fprintf(FILE *f, const char *fmt, ...);
int printf(const char *fmt, ...);
int fputc(int c, FILE *f);
int putc(int c, FILE *f);
int putchar(int c);
int fputs(const char *s, FILE *f);
int puts(const char *s);
size_t fwrite(const void *p, size_t size, size_t n, FILE *f);
size_t fread(void *p, size_t size, size_t n, FILE *f);
int fflush(FILE *f);
FILE *fopen(const char *path, const char *mode);
int fclose(FILE *f);
int getchar(void);
int fgetc(FILE *f);
int setvbuf(FILE *f, char *buf, int mode, size_t size);
int ferror(FILE *f);
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
int fseek(FILE *f, long off, int whence);
long ftell(FILE *f);
#endif
