/* C99 oracle for LogicEval_core.
 *
 * Prints one fact per line.  Every fact is the result of a real C
 * execution; run_diff.sh builds this file with gcc and clang at -O2 and
 * -O0, requires byte-identical outputs, and runs an ASan/UBSan build.
 *
 *   cast  <bits> <signed> <v> <r>      r = v converted to the integer type
 *   bin   <op> <a> <b> <r>             r = a op b, computed without overflow
 *   un    <op> <a> <r>                 neg, bnot (two's complement), lnot
 *   ubnot <a> <r>                      r = ~a on a 32-bit unsigned operand
 *   rel   <op> <a> <b> <r>             r = (a op b)
 *   valid <n> <off> <es> <lo> <hi> <r> r = 1 when the byte range
 *                                      off + es * (lo .. hi) lies inside a
 *                                      block of n bytes (empty ranges are
 *                                      valid); every valid range is
 *                                      written and read back
 *   sep   <es1> <o1> <l1> <h1> <es2> <o2> <l2> <h2> <r>
 *                                      r = 1 when two in-bounds ranges of
 *                                      one block share no byte, decided by
 *                                      writing two patterns
 *
 * No undefined, unspecified or implementation-defined behavior is used:
 * conversions to signed types are computed on unsigned values.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t next_u64(void) {
  uint64_t x = rng_state;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  rng_state = x;
  return x * UINT64_C(0x2545F4914F6CDD1D);
}

static int64_t range(int64_t lo, int64_t hi) {
  uint64_t span = (uint64_t)(hi - lo) + 1u;
  return lo + (int64_t)(next_u64() % span);
}

/* v converted to an integer type of `bits` bits, as a mathematical value. */
static int64_t convert(int64_t v, int bits, int is_signed) {
  uint64_t mask = (bits == 64) ? ~UINT64_C(0) : ((UINT64_C(1) << bits) - 1u);
  uint64_t u = (uint64_t)v & mask;
  if (is_signed && (u >> (bits - 1)) != 0u) {
    /* u - 2^bits, computed without leaving the range of int64_t. */
    return -(int64_t)(mask - u) - 1;
  }
  return (int64_t)u;
}

static const int64_t interesting[] = {
    0,          1,          -1,         2,          -2,         7,           -7,
    127,        128,        -128,       -129,       255,        256,         32767,
    32768,      -32768,     -32769,     65535,      65536,      2147483647,  -2147483647 - 1,
    2147483646, 1000000007, -1000000007};
#define N_INTERESTING ((int)(sizeof interesting / sizeof interesting[0]))

static int64_t pick(void) {
  if (next_u64() % 3u == 0u) {
    return interesting[next_u64() % (uint64_t)N_INTERESTING];
  }
  return range(-2147483647 - 1, 2147483647);
}

static void emit_casts(void) {
  static const int widths[] = {8, 16, 32};
  int i, w, s;
  for (i = 0; i < N_INTERESTING; i++) {
    for (w = 0; w < 3; w++) {
      for (s = 0; s < 2; s++) {
        int64_t v = interesting[i];
        printf("cast %d %d %" PRId64 " %" PRId64 "\n", widths[w], s, v, convert(v, widths[w], s));
      }
    }
  }
  for (i = 0; i < 300; i++) {
    int64_t v = range(-INT64_C(1000000000000), INT64_C(1000000000000));
    int bits = widths[next_u64() % 3u];
    int sg = (int)(next_u64() % 2u);
    printf("cast %d %d %" PRId64 " %" PRId64 "\n", bits, sg, v, convert(v, bits, sg));
  }
  /* The conversions agree with the native ones where those are defined. */
  for (i = 0; i < N_INTERESTING; i++) {
    int64_t v = interesting[i];
    if (convert(v, 8, 0) != (int64_t)(uint8_t)(uint64_t)v || convert(v, 16, 0) != (int64_t)(uint16_t)(uint64_t)v ||
        convert(v, 32, 0) != (int64_t)(uint32_t)(uint64_t)v) {
      printf("selfcheck failed\n");
    }
  }
}

static void emit_binops(void) {
  int i;
  for (i = 0; i < 500; i++) {
    int64_t a = pick();
    int64_t b = pick();
    printf("bin add %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, a + b);
    printf("bin sub %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, a - b);
    printf("bin mul %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, a * b);
    if (b != 0) {
      printf("bin div %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, a / b);
      printf("bin mod %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, a % b);
    }
  }
}

static void emit_unops(void) {
  int i;
  for (i = 0; i < 300; i++) {
    int64_t a = pick();
    uint32_t u = (uint32_t)(uint64_t)a;
    printf("un neg %" PRId64 " %" PRId64 "\n", a, -a);
    printf("un bnot %" PRId64 " %" PRId64 "\n", a, -a - 1);
    printf("un lnot %" PRId64 " %d\n", a, !a);
    printf("ubnot %" PRIu32 " %" PRIu32 "\n", u, (uint32_t)~u);
  }
  /* -a - 1 is the two's complement of a. */
  for (i = 0; i < N_INTERESTING; i++) {
    int32_t a = (int32_t)interesting[i];
    if ((int64_t)(~a) != -(int64_t)a - 1) {
      printf("selfcheck failed\n");
    }
  }
}

static void emit_rels(void) {
  int i;
  for (i = 0; i < 300; i++) {
    int64_t a = pick();
    int64_t b = (next_u64() % 4u == 0u) ? a : pick();
    printf("rel lt %" PRId64 " %" PRId64 " %d\n", a, b, a < b);
    printf("rel le %" PRId64 " %" PRId64 " %d\n", a, b, a <= b);
    printf("rel gt %" PRId64 " %" PRId64 " %d\n", a, b, a > b);
    printf("rel ge %" PRId64 " %" PRId64 " %d\n", a, b, a >= b);
    printf("rel eq %" PRId64 " %" PRId64 " %d\n", a, b, a == b);
    printf("rel ne %" PRId64 " %" PRId64 " %d\n", a, b, a != b);
  }
}

#define BLOCK 64
static unsigned char block[BLOCK];

static void emit_valid(void) {
  int i;
  for (i = 0; i < 400; i++) {
    int64_t n = range(1, BLOCK);
    int64_t es = (int64_t[]){1, 2, 4, 8}[next_u64() % 4u];
    int64_t off = range(-8, 40);
    int64_t lo = range(-4, 8);
    int64_t hi = range(-4, 12);
    int64_t first = off + es * lo;
    int64_t past = off + es * (hi + 1);
    int ok = (hi < lo) || (first >= 0 && past <= n);
    if (ok && hi >= lo) {
      int64_t k;
      for (k = first; k < past; k++) {
        block[k] = (unsigned char)(k + 1);
      }
      for (k = first; k < past; k++) {
        if (block[k] != (unsigned char)(k + 1)) {
          printf("selfcheck failed\n");
        }
      }
    }
    printf("valid %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %d\n", n, off, es, lo, hi, ok);
  }
}

static void emit_separated(void) {
  int i;
  for (i = 0; i < 400; i++) {
    int64_t es1 = (int64_t[]){1, 2, 4}[next_u64() % 3u];
    int64_t es2 = (int64_t[]){1, 2, 4}[next_u64() % 3u];
    int64_t o1 = range(0, 16);
    int64_t o2 = range(0, 16);
    int64_t l1 = range(0, 3);
    int64_t h1 = range(-1, 5);
    int64_t l2 = range(0, 3);
    int64_t h2 = range(-1, 5);
    int64_t f1 = o1 + es1 * l1;
    int64_t p1 = o1 + es1 * (h1 + 1);
    int64_t f2 = o2 + es2 * l2;
    int64_t p2 = o2 + es2 * (h2 + 1);
    int sep = 1;
    if (h1 >= l1 && h2 >= l2) {
      int64_t k;
      memset(block, 0, sizeof block);
      for (k = f1; k < p1; k++) {
        block[k] = 0xAA;
      }
      for (k = f2; k < p2; k++) {
        block[k] = 0x55;
      }
      for (k = f1; k < p1; k++) {
        if (block[k] != 0xAA) {
          sep = 0;
        }
      }
    }
    printf("sep %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %d\n",
           es1, o1, l1, h1, es2, o2, l2, h2, sep);
  }
}

int main(void) {
  emit_casts();
  emit_binops();
  emit_unops();
  emit_rels();
  emit_valid();
  emit_separated();
  return 0;
}
