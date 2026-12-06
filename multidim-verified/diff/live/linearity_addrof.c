// OPTS: -eva-msg-key d-multidim
#ifdef __FRAMAC__
#include <__fc_builtin.h>
#define MARK(n) Frama_C_show_each_##n(1)
#define SHOW(n, v) Frama_C_show_each_##n(v)
#define DUMP(a) Frama_C_domain_show_each(a)
#define IN(lo, hi, k) Frama_C_interval(lo, hi)
#define MAIN int main(void)
#else
#include <stdio.h>
#include <stdlib.h>
#define MARK(n) puts(#n " reached")
#define SHOW(n, v) printf(#n " %lld\n", (long long)(v))
#define DUMP(a) ((void)0)
static int g_argc; static char **g_argv;
#define IN(lo, hi, k) ((k) < g_argc ? atoi(g_argv[k]) : (lo))
#define MAIN int main_(void); int main(int argc, char **argv) { g_argc = argc; g_argv = argv; return main_(); } int main_(void)
#endif

int a[10]; int b[10];
MAIN { int j = 2; a[&b[j] - &b[0]] = 7; DUMP(a); j = 5; DUMP(a); int x = a[&b[j] - &b[0]]; MARK(after); SHOW(x, x); return 0; }
