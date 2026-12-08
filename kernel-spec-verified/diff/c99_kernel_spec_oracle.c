/* Part A: UB-free C99 ground truth for KernelSpec_core.

   run_diff.sh compiles this file with gcc and clang at -O0 and -O2
   (-std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror,
   byte-identical output required) and with gcc ASan+UBSan (no report
   allowed).

   Records (one per line):
     FLT <bits> <%a> <%.12g>      a binary64 value, its exact hexadecimal
                                  form and the 12-significant-digit literal
                                  Frama-C prints for it (Floating_point.pretty,
                                  Logic_const.treal, reduc bounds)
     F32 <bits> <%a> <%.12g>      the same for a binary32 value widened to
                                  binary64 (reduc prints Fval.F.to_float)
     NONFIN <bits> nan|inf|-inf   non-finite binary64 encodings
     MOD <a> <m> <a % m> <floor>  C99 truncated remainder and the floor
                                  remainder in [0, m) Eva's congruence uses
     GHOST <prog> full|erased <x> <y>
                                  non-ghost state after running a small
                                  program with its ghost statements executed
                                  (full) or erased (erased); the programs are
                                  mirrored in diff_probe_extracted.ml
     BOUND <name> <0|1>           a printed bound excludes the value it
                                  was printed for
     FACT <name> <0|1>            C99 facts the models rely on
   The extracted harness (Part E) replays every FLT / F32 / NONFIN / MOD /
   GHOST record through api_ext_bits, api_q12, api_eval_pred, api_in_gamma,
   api_ghost_exec and api_ghost_erase. */
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t bits64(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static double of_bits64(uint64_t u) { double x; memcpy(&x, &u, sizeof x); return x; }

static void flt(double x) {
  printf("FLT %" PRIu64 " %a %.12g\n", bits64(x), x, x);
}

static void f32(float f) {
  double x = (double)f;
  printf("F32 %" PRIu64 " %a %.12g\n", bits64(x), x, x);
}

static void nonfin(double x) {
  printf("NONFIN %" PRIu64 " %s\n", bits64(x), isnan(x) ? "nan" : (x > 0 ? "inf" : "-inf"));
}

/* deterministic 64-bit LCG (Knuth MMIX constants), unsigned wrap-around */
static uint64_t lcg_state = 42u;
static uint64_t lcg(void) {
  lcg_state = lcg_state * 6364136223846793005u + 1442695040888963407u;
  return lcg_state;
}

/* ---- ghost programs (locations: x, y non-ghost; g ghost; p -> x;
        gp ghost pointer -> y; gq ghost pointer to ghost -> g) ---- */
static void asm_set(int *dst, int v) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
  __asm__ volatile("movl %1, %0" : "=r"(*dst) : "r"(v));
#else
  *dst = v;
#endif
}

static void ghost(const char *name, int full) {
  int x = 5, y = 7, g = 0;
  int *p = &x;
  int *gp = &y;
  int *gq = &g;
  (void)gp;
  if (strcmp(name, "legal") == 0) {
    if (full) g = x + y;          /* ghost */
    x = x + 1;
  } else if (strcmp(name, "legal_ptr") == 0) {
    if (full) { if (x) *gq = 9; } /* ghost */
    *p = 3;
  } else if (strcmp(name, "builtin") == 0) {
    if (full) memset(&x, 0, sizeof x); /* ghost __builtin_memset */
    y = x + 1;
  } else if (strcmp(name, "asm") == 0) {
    if (full) asm_set(&y, 4);     /* ghost __asm__ output */
    x = y;
  }
  (void)g;
  printf("GHOST %s %s %d %d\n", name, full ? "full" : "erased", x, y);
}

int main(void) {
  /* binary64: values of the live reproducers, ties, powers of ten,
     subnormals, extremes */
  const double fixed[] = {
    1.0 / 3.0, 0.25, 1e308, 0.1, -0.1, 1.0, 1.5, 2.0 / 3.0, 1e-5, 123456.789,
    3.814697265625e-06,  /* 2^-18: 13 significant digits, exact tie at 12 */
    1234567890125.0,     /* exact tie, rounds to even (down) */
    1234567890135.0,     /* exact tie, rounds to even (up) */
    0.5, 9.5367431640625e-07, 4294967296.0, 9007199254740993.0,
    DBL_MAX, DBL_MIN, DBL_EPSILON, -DBL_MAX, 4.9406564584124654e-324,
    2.2250738585072009e-308, 1e22, 1e23, -1e-300, 0.30000000000000004,
    999999999999.5, 999999999999.0, 99999999999.95, 0.000123456789012345};
  for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) flt(fixed[i]);
  for (int k = -30; k <= 30; k++) flt(pow(10.0, (double)k));
  for (int k = -1074; k <= 1023; k += 37) flt(ldexp(1.0, k));
  for (int i = 0; i < 400; i++) {
    uint64_t u = lcg();
    double x = of_bits64(u);
    if (isnan(x) || isinf(x)) continue;
    flt(x);
  }
  /* binary32 */
  const float ffixed[] = {0.1f, 1.0f / 3.0f, 0.25f, FLT_MAX, FLT_MIN, 1e-45f, -2.5f, 16777217.0f, 0.3f};
  for (size_t i = 0; i < sizeof ffixed / sizeof ffixed[0]; i++) f32(ffixed[i]);
  for (int i = 0; i < 100; i++) {
    uint32_t u = (uint32_t)(lcg() >> 32);
    float f;
    memcpy(&f, &u, sizeof f);
    if (isnan(f) || isinf(f)) continue;
    f32(f);
  }
  nonfin(NAN);
  nonfin(-NAN);
  nonfin(HUGE_VAL);
  nonfin(-HUGE_VAL);
  /* remainders */
  for (int a = -24; a <= 24; a++)
    for (int m = 1; m <= 8; m++) {
      int tr = a % m;
      int fl = ((a % m) + m) % m;
      printf("MOD %d %d %d %d\n", a, m, tr, fl);
    }
  printf("MOD -399 4 %d %d\n", -399 % 4, ((-399 % 4) + 4) % 4);
  /* ghost programs */
  const char *progs[] = {"legal", "legal_ptr", "builtin", "asm"};
  for (int i = 0; i < 4; i++) {
    ghost(progs[i], 1);
    ghost(progs[i], 0);
  }
  /* bounds printed with 12 significant digits, re-read by the compiler */
  volatile double third = 1.0 / 3.0;
  volatile double big = 1e308;
  volatile float tenth = 0.1f;
  char buf[64];
  snprintf(buf, sizeof buf, "%.12g", third);
  printf("BOUND third_above_literal %d\n", third > strtod(buf, NULL));
  snprintf(buf, sizeof buf, "%.12g", (double)tenth);
  printf("BOUND f32_tenth_above_literal %d\n", (double)tenth > strtod(buf, NULL));
  snprintf(buf, sizeof buf, "%.12g", big);
  printf("BOUND 1e308_literal_is_1e+308 %d\n", strcmp(buf, "1e+308") == 0);
  /* facts */
  volatile double zero = 0.0;
  double qnan = zero / zero;
  printf("FACT nan_unordered %d\n", !(qnan == qnan) && !(qnan <= 1.0) && !(qnan >= 1.0));
  printf("FACT rem_truncates %d\n", (-399 % 4 == -3) && (-7 % 2 == -1) && (7 % -2 == 1));
  printf("FACT floor_mod_nonneg %d\n", (((-399 % 4) + 4) % 4) == 1);
  printf("FACT third_hex %d\n", bits64(1.0 / 3.0) == UINT64_C(4599676419421066581));
  printf("FACT 1e308_bits %d\n", bits64(1e308) == UINT64_C(9214871658872686752));
  printf("FACT int_is_32_bit %d\n", (int)sizeof(int) == 4);
  return 0;
}
