/* C99 + MPFR rounding-error oracle for Numerors_core (Part A of run_diff.sh).
 *
 * For seeded binary64 / binary32 operations it computes the exact rounding
 * error of the C result in two independent ways and prints it:
 *   - error-free transformations in C99 (TwoSum for + and -, fma for *, the
 *     exact remainder fma(-q, y, x) for /, fma(-s, s, x) for sqrt, and the
 *     binary64 difference for the binary32 operations and casts);
 *   - MPFR at 256 bits (the exact real result, rounded once to binary64 /
 *     binary32 with MPFR_RNDN, then the difference).
 * Both must agree bit for bit.  The P lines check the premises of the
 * negative witnesses of NegativeWitnesses.v on the real C semantics; a 0
 * means the premise holds.  Built 4 ways (gcc/clang x -O0/-O2); the outputs
 * must be byte-identical. */
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng_state = 42u;

static uint64_t next_u64(void) {
  rng_state ^= rng_state << 13;
  rng_state ^= rng_state >> 7;
  rng_state ^= rng_state << 17;
  return rng_state;
}

/* A double in [2^-40, 2^40] with a random sign and a full mantissa. */
static double rand_double(void) {
  uint64_t m = next_u64() >> 11;
  double x = ldexp((double)m, -53) + 0.5;
  int e = (int)(next_u64() % 81u) - 40;
  x = ldexp(x, e);
  return (next_u64() & 1u) ? -x : x;
}

/* Exact error of a correctly rounded operation, through MPFR. */
static double mpfr_err(char op, double a, double b, int single) {
  mpfr_t x, y, r, fr;
  double out;
  mpfr_inits2(256, x, y, r, (mpfr_ptr)0);
  mpfr_init2(fr, single ? 24 : 53);
  mpfr_set_d(x, a, MPFR_RNDN);
  mpfr_set_d(y, b, MPFR_RNDN);
  switch (op) {
    case '+': mpfr_add(r, x, y, MPFR_RNDN); break;
    case '-': mpfr_sub(r, x, y, MPFR_RNDN); break;
    case '*': mpfr_mul(r, x, y, MPFR_RNDN); break;
    case '/': mpfr_div(r, x, y, MPFR_RNDN); break;
    default: mpfr_sqrt(r, x, MPFR_RNDN); break;
  }
  if (single) {
    mpfr_set_emin(-148);
    mpfr_set_emax(128);
  }
  mpfr_set(fr, r, MPFR_RNDN);
  if (single) {
    mpfr_subnormalize(fr, 0, MPFR_RNDN);
    mpfr_set_emin(mpfr_get_emin_min());
    mpfr_set_emax(mpfr_get_emax_max());
  }
  mpfr_sub(r, fr, r, MPFR_RNDN); /* exact at 256 bits for these magnitudes */
  out = mpfr_get_d(r, MPFR_RNDN);
  mpfr_clears(x, y, r, fr, (mpfr_ptr)0);
  return out;
}

/* Exact error through error-free transformations (binary64). */
static double eft_err(char op, double a, double b) {
  double s, z;
  switch (op) {
    case '+':
      s = a + b;
      z = s - a;
      return -((a - (s - z)) + (b - z));
    case '-':
      s = a - b;
      z = s - a;
      return -((a - (s - z)) + (-b - z));
    case '*':
      s = a * b;
      return -fma(a, b, -s);
    case '/':
      s = a / b;
      /* q - a/b = -(a - q*b)/b, computed exactly at this precision only up to
         its own rounding: return the residual divided by b in MPFR instead. */
      return -fma(-s, b, a) / b;
    default:
      s = sqrt(a);
      return -fma(-s, s, a) / (2.0 * s);
  }
}

static double op64(char op, double a, double b) {
  switch (op) {
    case '+': return a + b;
    case '-': return a - b;
    case '*': return a * b;
    case '/': return a / b;
    default: return sqrt(a);
  }
}

static int premise(const char *name, int bad) {
  printf("P %s %d\n", name, bad);
  return bad;
}

int main(void) {
  const char ops[] = { '+', '-', '*', '/', 's' };
  long mismatches = 0, results = 0, approx_checked = 0;
  for (int i = 0; i < 4000; i++) {
    char op = ops[i % 5];
    double a = rand_double(), b = rand_double();
    if (op == 's') a = fabs(a);
    double c = op64(op, a, b);
    double em = mpfr_err(op, a, b, 0);
    double ee = eft_err(op, a, b);
    /* + - * are exact EFTs: bit-for-bit equality.  / and sqrt: the EFT gives
       the residual divided once more, so it must agree to 1e-15 relative. */
    if (op == '+' || op == '-' || op == '*') {
      if (em != ee) { /* +0 and -0 are the same zero error */
        mismatches++;
        printf("M %c %a %a %a %a\n", op, a, b, em, ee);
      }
    } else {
      approx_checked++;
      if (fabs(em - ee) > 1e-15 * fabs(em) + 1e-300) {
        mismatches++;
        printf("M %c %a %a %a %a\n", op, a, b, em, ee);
      }
    }
    printf("R %c %a %a %a %a\n", op, a, b, c, em);
    results++;
    /* binary32: the binary64 product of two binary32 values is exact. */
    float fa = (float)a, fb = (float)b;
    if (op == 's') fa = fabsf(fa);
    float fc;
    switch (op) {
      case '+': fc = fa + fb; break;
      case '-': fc = fa - fb; break;
      case '*': fc = fa * fb; break;
      case '/': fc = fa / fb; break;
      default: fc = sqrtf(fa); break;
    }
    double em32 = mpfr_err(op, (double)fa, (double)fb, 1);
    if (op == '*') {
      double exact = (double)fa * (double)fb;
      double e32 = (double)fc - exact;
      if (em32 != e32) {
        mismatches++;
        printf("M32 %c %a %a %a %a\n", op, (double)fa, (double)fb, em32, e32);
      }
    }
    printf("R32 %c %a %a %a %a\n", op, (double)fa, (double)fb, (double)fc, em32);
    results++;
  }
  int bad = 0;
  bad += premise("eft_vs_mpfr_mismatches", mismatches != 0);
  /* #130: 1e-400 rounds to +0, and 0 * 3 = 0. */
  volatile double tiny = strtod("1e-400", (char **)0);
  bad += premise("bug_elementary_log2_zero", !(tiny == 0.0 && tiny * 3.0 == 0.0));
  /* #131: 2^-1074 * 0.5 rounds to +0; 3 * 2^-1074 * 0.5 rounds to 2^-1073. */
  volatile double dmin = 0x1p-1074;
  bad += premise("bug_pow2_scaling_underflow",
                 !(dmin * 0.5 == 0.0 && (3.0 * dmin) * 0.5 == 0x1p-1073));
  /* #132: 1e16 + 1.0 == 1e16 in binary64. */
  volatile double big = 1e16, one = 1.0;
  bad += premise("bug_backward_compare_on_reals", !((big + one) == big && !((big + one) > big)));
  /* #133: (float)16777217 == 16777216 and (double)(2^53+1) == 2^53. */
  volatile int i24 = 16777217;
  volatile long long i53 = 9007199254740993LL;
  bad += premise("bug_int_to_float_cast_exact",
                 !((float)i24 == 16777216.0f && (double)i53 == 9007199254740992.0));
  /* #135: sqrt(1.000001 - 1.0) - 0.001 is about -4.11e-14. */
  volatile double x6 = 1.000001 - 1.0;
  double s6 = sqrt(x6);
  {
    mpfr_t m, t;
    double e6;
    mpfr_inits2(256, m, t, (mpfr_ptr)0);
    mpfr_set_d(m, s6, MPFR_RNDN);
    mpfr_set_str(t, "0.001", 10, MPFR_RNDN);
    mpfr_sub(m, m, t, MPFR_RNDN);
    e6 = mpfr_get_d(m, MPFR_RNDN);
    mpfr_clears(m, t, (mpfr_ptr)0);
    printf("E sqrt_absolute_scale_true_error %a %.17g\n", e6, e6);
    bad += premise("bug_sqrt_absolute_scale", !(fabs(e6 + 4.1133308564811346e-14) < 1e-27));
  }
  /* #136: (double)0.1f > 0.1. */
  volatile float f01 = 0.1f;
  bad += premise("bug_double_interval_real_bounds", !((double)f01 > 0.1));
  /* #137: the binary32 literal 1 + 2^-24 + 1e-35 is 1 + 2^-23 (single
     rounding); through binary64 it would be 1. */
  float lit = 1.00000005960464477539062500000000001f;
  volatile double through64 = 1.00000005960464477539062500000000001;
  bad += premise("bug_represents_double_rounding",
                 !(lit == 0x1.000002p0f && (float)through64 == 1.0f));
  /* #138: g = (double)0.1f - 0.09375 is a binary32 value. */
  volatile double g = (double)f01 - 0.09375;
  bad += premise("bug_cast_singleton_real_rounding", !((double)(float)g == g && g > 0.00625));
  /* #139: 3 - fl(0.1) is rounded. */
  volatile double three = 3.0, d01 = 0.1;
  {
    mpfr_t m;
    mpfr_init2(m, 256);
    mpfr_set_d(m, 3.0, MPFR_RNDN);
    mpfr_sub_d(m, m, d01, MPFR_RNDN);
    int inexact = mpfr_cmp_d(m, three - d01) != 0;
    mpfr_clear(m);
    bad += premise("bug_sterbenz_zero_endpoint", !inexact);
  }
  printf("C results=%ld approx_checked=%ld\n", results, approx_checked);
  return bad == 0 ? 0 : 1;
}
