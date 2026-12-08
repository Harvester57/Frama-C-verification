/* Part A ground truth for WpVc_core: UB-free C99 facts the model relies on.
 *   DIV a b q r   : C99 6.5.5 truncated division and remainder (b != 0)
 *   WRAP8 v w     : (signed char) conversion of v (C99 6.3.1.3, two's complement)
 *   WRAPU8 v w    : (unsigned char) conversion of v (C99 6.3.1.3p2, modular)
 *   SW64 u k      : switch on unsigned long long u with labels 0, 2^63, 2^64-1
 * Compiled 4 ways (gcc/clang x -O0/-O2) plus gcc ASan+UBSan; all outputs
 * must be byte-identical. */
#include <stdio.h>

static int sw64(unsigned long long u) {
  switch (u) {
    case 0ULL: return 1;
    case 0x8000000000000000ULL: return 2;
    case 0xFFFFFFFFFFFFFFFFULL: return 3;
    default: return 0;
  }
}

int main(void) {
  int a, b, v;
  for (a = -40; a <= 40; a++) {
    for (b = -9; b <= 9; b++) {
      if (b == 0) continue;
      printf("DIV %d %d %d %d\n", a, b, a / b, a % b);
    }
  }
  for (v = -300; v <= 300; v++) {
    printf("WRAP8 %d %d\n", v, (int)(signed char)v);
    printf("WRAPU8 %d %d\n", v, (int)(unsigned char)v);
  }
  {
    unsigned long long us[6] = {0ULL, 1ULL, 0x7FFFFFFFFFFFFFFFULL, 0x8000000000000000ULL,
                                0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};
    int i;
    for (i = 0; i < 6; i++) printf("SW64 %llu %d\n", us[i], sw64(us[i]));
  }
  return 0;
}
