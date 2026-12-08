/* Keyed observation of a value: under Frama-C, Eva prints
   "Frama_C_show_each_<key>: {v}"; compiled, the program prints "key=v". */
#ifndef CIL_SHOW_H
#define CIL_SHOW_H
#include <stdio.h>
#ifdef __FRAMAC__
#define SHOW(key, x) Frama_C_show_each_##key((long long)(x))
#define SHOWF(key, x) Frama_C_show_each_##key((double)(x))
#else
#define SHOW(key, x) printf(#key "=%lld\n", (long long)(x))
#define SHOWF(key, x) printf(#key "=%a\n", (double)(x))
#endif
#endif
