// OPTS: -eva-msg-key d-multidim
// ARGS: 1
// ARGS: 0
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

/* Fully defined: u.i is the last stored member and is never overwritten; u.c is only READ (an access to the
   object representation through a character type, 6.5p7, and 6.5.2.3 footnote 95 in C11). Only the byte order
   is implementation-defined (the low byte is tested here; on a big-endian ABI test the high byte instead). */
union U { char c; int i; };
MAIN { union U u; u.i = IN(0, 1, 1) ? 0x01020300 : 0x01020301; DUMP(u); if (u.c == 0) { DUMP(u); int x = u.i; MARK(after); SHOW(x, x); } MARK(end); return 0; }
