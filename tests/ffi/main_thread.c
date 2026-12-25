// `lee_platform_main`: a library keeps the process main thread (as a GUI
// event loop must on macOS) and runs the Lee program from another thread.
#include <pthread.h>
#include <stdint.h>
#ifdef __APPLE__
static int on_main(void) { return pthread_main_np(); }
#else
#include <sys/syscall.h>
#include <unistd.h>
static int on_main(void) { return getpid() == (pid_t)syscall(SYS_gettid); }
#endif

static int g_hook_on_main;
static void (*g_run)(void);

static void *worker(void *a) {
    (void)a;
    g_run();
    return 0;
}

int lee_platform_main(int argc, char **argv, void (*run_lee)(void)) {
    (void)argc;
    (void)argv;
    g_hook_on_main = on_main();
    g_run = run_lee;
    pthread_t t;
    pthread_create(&t, 0, worker, 0);
    pthread_join(t, 0);
    return 0;
}

uint64_t lee_test_hook_on_main(void) { return (uint64_t)g_hook_on_main; }
uint64_t lee_test_lee_on_main(void) { return (uint64_t)on_main(); }
