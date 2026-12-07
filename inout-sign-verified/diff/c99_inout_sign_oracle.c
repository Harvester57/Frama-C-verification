/* C99 oracle for InoutSign_core.
 *
 * Prints, one fact per line, the concrete results that Part E replays
 * against the extracted model:
 *   bin <code> <x> <y> <r>   binary operator <code> (InoutSignApi.binop_of_code)
 *   un <op> <x> <r>          unary minus (neg), ~ (bnot), ! (lnot) on int
 *   cast <bits> <signed> <x> <r>   conversion of int x to a narrow type
 *   wrapu <x> <r>            conversion of int x to unsigned int
 *   fmul <a_bits> <b_bits> <r_bits>   binary64 product (bit patterns)
 * Every operation is defined behaviour (small operands, no overflow); the
 * narrow signed conversions are implementation-defined (two's complement
 * on every compiler of the four-way check).  Compiled with gcc and clang
 * at -O0 and -O2 (byte-identical outputs required) and under ASan/UBSan. */
#include <stdio.h>
#include <string.h>
#include <stdint.h>

static const int samples[] = {-100, -7, -3, -2, -1, 0, 1, 2, 3, 5, 7, 64, 100};
#define NSAMPLES ((int)(sizeof samples / sizeof samples[0]))

static uint64_t bits_of(double d) {
  uint64_t b;
  memcpy(&b, &d, sizeof b);
  return b;
}

int main(void) {
  int i, j;
  for (i = 0; i < NSAMPLES; i++) {
    for (j = 0; j < NSAMPLES; j++) {
      int x = samples[i], y = samples[j];
      printf("bin 0 %d %d %d\n", x, y, x + y);
      printf("bin 1 %d %d %d\n", x, y, x - y);
      printf("bin 2 %d %d %d\n", x, y, x * y);
      if (y != 0) {
        printf("bin 3 %d %d %d\n", x, y, x / y);
        printf("bin 4 %d %d %d\n", x, y, x % y);
      }
      printf("bin 7 %d %d %d\n", x, y, x < y);
      printf("bin 8 %d %d %d\n", x, y, x > y);
      printf("bin 9 %d %d %d\n", x, y, x <= y);
      printf("bin 10 %d %d %d\n", x, y, x >= y);
      printf("bin 11 %d %d %d\n", x, y, x == y);
      printf("bin 12 %d %d %d\n", x, y, x != y);
      printf("bin 13 %d %d %d\n", x, y, x & y);
      printf("bin 14 %d %d %d\n", x, y, x ^ y);
      printf("bin 15 %d %d %d\n", x, y, x | y);
      printf("bin 16 %d %d %d\n", x, y, x && y);
      printf("bin 17 %d %d %d\n", x, y, x || y);
    }
  }
  for (i = 0; i < NSAMPLES; i++) {
    int x = samples[i];
    printf("un neg %d %d\n", x, -x);
    printf("un bnot %d %d\n", x, ~x);
    printf("un lnot %d %d\n", x, !x);
  }
  {
    static const int wide[] = {-300, -200, -129, -128, -1, 0, 1, 127, 128, 200, 255, 256, 300};
    for (i = 0; i < (int)(sizeof wide / sizeof wide[0]); i++) {
      int x = wide[i];
      printf("cast 8 0 %d %d\n", x, (int)(unsigned char)x);
      printf("cast 8 1 %d %d\n", x, (int)(signed char)x);
      printf("cast 16 0 %d %d\n", x, (int)(unsigned short)x);
      printf("wrapu %d %u\n", x, (unsigned)x);
    }
  }
  {
    static const double as[] = {1.0, -1.0, 2.5, -0.5};
    static const double zs[] = {0.0, -0.0};
    for (i = 0; i < 4; i++) {
      for (j = 0; j < 2; j++) {
        volatile double a = as[i], b = zs[j];
        double r = a * b;
        printf("fmul %llu %llu %llu\n", (unsigned long long)bits_of(a), (unsigned long long)bits_of(b),
               (unsigned long long)bits_of(r));
      }
    }
  }
  return 0;
}
