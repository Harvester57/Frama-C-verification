/* Part A ground truth for WpBackend_core (UB-free C99).
   - LIT <text> <num> <den>: the exact value of a floating constant as the C
     compiler reads it (6.4.4.2), for constants exactly representable in
     their type, as a reduced fraction with a power-of-two denominator.
     Replayed against api_parse_literal / api_parse_literal_upstream.
   - SHR/QUO/MOD/AND/BIT <x> <k> <v>: uint32 identities behind TacShift,
     TacModMask and TacBittest. Replayed against the model semantics. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>

struct lit {
  const char *text;
  double value;
};

#define L(x) { #x, (double)(x) }

static const struct lit lits[] = {
  L(0x1.8p1f), L(0x1.8p1F), L(0x1.8p1), L(0x1.8p1l), L(0x1.8p1L),
  L(0X1.8P1f), L(0x1p0f), L(0x1p3), L(0x1p-3f), L(0x1p-10),
  L(0xAp0f), L(0xa.8p0), L(0x10p-4f), L(0x0.8p1), L(0x1.fp4f),
  L(0x3.cp-2), L(0xff.ffp0f), L(0x1.0p+2f), L(0x7p-1L), L(0x0.01p8),
  L(0x123p-5f), L(0xF.Fp+1), L(0x2p+5), L(0x1.5p2f), L(0x.8p1f),
  L(1.5e1), L(2.5f), L(0.25), L(5.0e-1f), L(1e3),
  L(100.0), L(3.75L), L(1.5E+2f), L(0.5e1), L(7.0),
  L(12.5e-1), L(0.0625f), L(6.), L(1.25l), L(8e0F),
};

static void print_exact(const char *text, double v) {
  int e = 0;
  double m = frexp(v, &e); /* v = m * 2^e, 0.5 <= |m| < 1 */
  int64_t num = (int64_t)ldexp(m, 53);
  int64_t den = 1;
  e -= 53;
  while (num != 0 && num % 2 == 0) {
    num /= 2;
    e += 1;
  }
  if (num == 0) {
    e = 0;
  }
  while (e > 0) {
    num *= 2;
    e -= 1;
  }
  while (e < 0) {
    den *= 2;
    e += 1;
  }
  printf("LIT %s %lld %lld\n", text, (long long)num, (long long)den);
}

int main(void) {
  static const uint32_t xs[] = {0u, 1u, 5u, 7u, 255u, 256u, 1000u, 65535u,
                                0x12345678u, 0x80000000u, 0xdeadbeefu, 0xffffffffu};
  static const unsigned ks[] = {0u, 1u, 3u, 7u, 8u, 16u, 31u};
  size_t i, j;
  for (i = 0; i < sizeof lits / sizeof lits[0]; i++) {
    print_exact(lits[i].text, lits[i].value);
  }
  for (i = 0; i < sizeof xs / sizeof xs[0]; i++) {
    for (j = 0; j < sizeof ks / sizeof ks[0]; j++) {
      uint32_t x = xs[i];
      unsigned k = ks[j];
      uint32_t p = (uint32_t)1u << k;
      printf("SHR %lu %u %lu\n", (unsigned long)x, k, (unsigned long)(x >> k));
      printf("QUO %lu %u %lu\n", (unsigned long)x, k, (unsigned long)(x / p));
      printf("MOD %lu %u %lu\n", (unsigned long)x, k, (unsigned long)(x % p));
      printf("AND %lu %u %lu\n", (unsigned long)x, k, (unsigned long)(x & (p - 1u)));
      printf("BIT %lu %u %u\n", (unsigned long)x, k, (unsigned)((x >> k) & 1u));
    }
  }
  return 0;
}
