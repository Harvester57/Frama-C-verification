/* C99 ground-truth oracle for Eacsl_core (Part A of run_diff.sh).
 *
 * UB-free C99: compiled with gcc and clang at -O0 and -O2 (byte-identical
 * output required) and under ASan/UBSan (no report allowed).  It prints:
 *   FACT <name> <0|1>        ground truth of every live-defect reproducer
 *   ARITH <op> <a> <b> <r>   ACSL integer semantics (truncated / and %,
 *                            shifts as multiplication / floor division,
 *                            two's-complement bitwise operators) on edge
 *                            values, computed without overflow in long long
 *   F64 <bits> <mant> <exp>  exact value of a double, x = mant * 2^exp
 *   G12 <bits> <text>        glibc "%.12g" rendering of a double
 *   F32 <bits32> <bits64>    exact widening (double)f of a float
 */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

static unsigned long long bits_of_double(double x) {
  unsigned long long u;
  memcpy(&u, &x, sizeof u);
  return u;
}

static unsigned int bits_of_float(float x) {
  unsigned int u;
  memcpy(&u, &x, sizeof u);
  return u;
}

static void fact(const char *name, int value) { printf("FACT %s %d\n", name, value ? 1 : 0); }

/* ACSL integer semantics on operands that fit in int: every result fits in
 * long long, so no operation below overflows. */
static long long floor_div_pow2(long long a, int n) {
  long long p = 1LL << n;
  long long q = a / p;
  if (a % p != 0 && a < 0) q -= 1;
  return q;
}

static void arith_records(void) {
  static const long long vals[] = {INT_MIN, -65536, -7, -2, -1, 0, 1, 2, 7, 65535, INT_MAX};
  const int n = (int)(sizeof vals / sizeof vals[0]);
  int i, j;
  for (i = 0; i < n; i++) {
    for (j = 0; j < n; j++) {
      long long a = vals[i], b = vals[j];
      printf("ARITH add %lld %lld %lld\n", a, b, a + b);
      printf("ARITH sub %lld %lld %lld\n", a, b, a - b);
      printf("ARITH mul %lld %lld %lld\n", a, b, a * b);
      if (b != 0) {
        printf("ARITH div %lld %lld %lld\n", a, b, a / b);
        printf("ARITH mod %lld %lld %lld\n", a, b, a % b);
      }
      printf("ARITH and %lld %lld %lld\n", a, b, a & b);
      printf("ARITH or %lld %lld %lld\n", a, b, a | b);
      printf("ARITH xor %lld %lld %lld\n", a, b, a ^ b);
      if (b >= 0 && b <= 31) {
        long long r = a < 0 ? -((-a) * (1LL << b)) : a * (1LL << b);
        printf("ARITH shl %lld %lld %lld\n", a, b, r);
        printf("ARITH shr %lld %lld %lld\n", a, b, floor_div_pow2(a, (int)b));
      }
    }
  }
}

static void f64_record(double x) {
  int e = 0;
  double m;
  long long mant;
  if (x == 0.0) {
    printf("F64 %llu 0 0\n", bits_of_double(x));
    return;
  }
  m = frexp(x, &e);
  mant = (long long)ldexp(m, 53);
  e -= 53;
  while (mant % 2 == 0) {
    mant /= 2;
    e += 1;
  }
  printf("F64 %llu %lld %d\n", bits_of_double(x), mant, e);
}

static void float_records(void) {
  static const double ds[] = {0.0, -0.0, 0.1, 0.25, 0.5, 1.0, 1.5, 3.141592653589793,
                              1e16, 1e-300, 4.9e-324, 123456.789, -2.75, 1e300, DBL_MAX,
                              DBL_MIN, 2.220446049250313e-16, 1.0000000000000002};
  static const float fs[] = {0.1f, 0.2f, 0.3f, 1.0f / 3.0f, 16777216.0f, 16777217.0f,
                             -0.0f, 1e30f, 1e-30f, FLT_MAX, FLT_MIN, 0.5f};
  const int nd = (int)(sizeof ds / sizeof ds[0]);
  const int nf = (int)(sizeof fs / sizeof fs[0]);
  int i;
  for (i = 0; i < nd; i++) {
    f64_record(ds[i]);
    printf("G12 %llu %.12g\n", bits_of_double(ds[i]), ds[i]);
  }
  for (i = 0; i < nf; i++) {
    double w = (double)fs[i];
    printf("F32 %u %llu\n", bits_of_float(fs[i]), bits_of_double(w));
    f64_record(w);
    printf("G12 %llu %.12g\n", bits_of_double(w), w);
  }
}

static void defect_facts(void) {
  char buf[64];
  long long abuf[2] = {0, 0};
  const char *odd = (const char *)abuf + 1;
  volatile double g12 = 0.10000000149;
  volatile float vf = 0.1f;
  float f = vf;
  volatile double vpi = 3.141592653589793;
  double pi = vpi;
  struct {
    unsigned long long a : 40;
  } s;
  int x = 0;
  int *p = NULL;
  volatile int c = 0;
  long long q;

  /* 1. float_literal_trunc: ACSL [f != 0.1f] is false; the generated check
   *    [(double)f != 0.10000000149] is true. */
  fact("float_literal_acsl_ne_is_false", !(f != 0.1f));
  fact("float_literal_generated_ne_is_true", (double)f != g12);
  snprintf(buf, sizeof buf, "%.12g", (double)f);
  fact("float_literal_g12_text", strcmp(buf, "0.10000000149") == 0);
  fact("pi_literal_acsl_ne_is_false", !(pi != 3.141592653589793));
  fact("pi_literal_generated_ne_is_true", pi != 3.14159265359);
  fact("half_literal_exact", (double)0.5f == 0.5);

  /* 2. initialized_empty_range: [&x + (1 .. 0)] has 4 * (0 - 1 + 1) = 0 bytes. */
  fact("empty_range_has_zero_bytes", 4 * (0 - 1 + 1) == 0);

  /* 3. tif_register_unguarded: the conditional never reads *p. */
  fact("tif_value_is_zero", (c != 0 ? *p : 0) == 0);
  fact("tif_pointer_is_null", p == NULL);
  (void)x;

  /* 4. range_size_stale_n2: 4 * (1 - (-4611686018427387905) + 1) > LLONG_MAX. */
  fact("range_count_exceeds_llong_div4", 4611686018427387907ULL > (unsigned long long)LLONG_MAX / 4ULL);
  fact("range_lower_offset_negative", -4611686018427387905LL < 0);

  /* 5. quantif_guard_stale_bound: the only i is LLONG_MAX - 1 > 0. */
  fact("quantif_single_value_positive", LLONG_MAX - 1 > 0);
  fact("quantif_llong_exit_exceeds_long", (unsigned long long)LLONG_MAX + 1ULL > (unsigned long long)LLONG_MAX);

  /* 6. real_cast_arith_crash: (real)1 / 2 == 0.5 exactly. */
  fact("real_cast_div_half", (double)1 / 2 == 0.5);

  /* 7. ull_bitfield_gmp_crash. */
  s.a = 5;
  fact("ull_bitfield_plus_one", s.a + 1 == 6);

  /* 8. rem_int_min_overflow: INT_MIN % -1 == 0 mathematically. */
  q = (long long)INT_MIN % -1LL;
  fact("int_min_rem_minus_one_is_zero", q == 0);
  fact("int_min_quot_minus_one_exceeds_int", -(long long)INT_MIN > (long long)INT_MAX);

  /* 10. exists_conjunct_dropped: no i in 0 .. 1 with i == 100 && i >= 0. */
  {
    int i, found = 0;
    for (i = 0; i <= 1; i++)
      if (i == 100 && i >= 0) found = 1;
    fact("exists_conjunction_is_false", found == 0);
  }

  /* 9. runtime_shadow_misaligned: odd addresses are not 8-aligned. */
  fact("odd_address_not_word_aligned", ((unsigned long)odd % 8UL) != 0);
}

int main(void) {
  defect_facts();
  arith_records();
  float_records();
  return 0;
}
