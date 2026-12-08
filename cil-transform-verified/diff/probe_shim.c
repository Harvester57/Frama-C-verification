/* Link shim for the Part C probe corpus (diff/probes/): definitions of the
   Frama-C libc VLA allocation builtins that frama-c -print -ocode emits for
   variable-length arrays, so the printed programs link with gcc / clang. */
#include <stdlib.h>
void *__fc_vla_alloc(unsigned long n) { return malloc(n ? n : 1); }
void __fc_vla_free(void *p) { free(p); }
