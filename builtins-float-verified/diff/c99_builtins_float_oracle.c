/* C99 IEEE-754 / libm ground truth for BuiltinsFloat_core.
 *
 * Built 6 ways by run_diff.sh (gcc and clang at -O0 and -O2 with -lm, and
 * gcc and clang with ASan+UBSan); the six outputs must be byte-identical.
 * Every input goes through a volatile so that no compiler folds a libm call
 * at compile time: the values printed are those of the run-time libm.
 *
 * Two kinds of lines:
 *   R <fn> <arg bits...> <result bits>      concrete results (hex bit patterns)
 *   P <premise> <count>                     Annex F premises of the Rocq
 *                                           theorems, checked on the libm;
 *                                           the count is the number of
 *                                           violations (must be 0).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t bits64(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static uint32_t bits32(float x) { uint32_t u; memcpy(&u, &x, sizeof u); return u; }
static double from64(uint64_t u) { double x; memcpy(&x, &u, sizeof x); return x; }
static float from32(uint32_t u) { float x; memcpy(&x, &u, sizeof x); return x; }

/* Total order of FvalVerified: -0 < +0, NaN below everything (only used on non-NaN). */
static int64_t key64(double x) {
  int64_t b = (int64_t)bits64(x);
  return b >= 0 ? b : (int64_t)(b ^ INT64_MAX);
}
static int le64(double a, double b) { return key64(a) <= key64(b); }
static int32_t key32(float x) {
  int32_t b = (int32_t)bits32(x);
  return b >= 0 ? b : (int32_t)(b ^ INT32_MAX);
}
static int le32(float a, float b) { return key32(a) <= key32(b); }

static volatile double vd;
static volatile float vf;
static double V(double x) { vd = x; return vd; }
static float VF(float x) { vf = x; return vf; }

static const double D[] = {
  0.0, -0.0, 1.0, -1.0, 2.0, -2.0, 0.5, -0.5, 3.0, -3.0, 0.1, -0.1,
  1.5707963267948966, -1.5707963267948966, 3.141592653589793, -3.141592653589793,
  0.7853981633974483, 1e20, -1e20, 1e300, -1e300, 1e-300, 4.9406564584124654e-324,
  -4.9406564584124654e-324, 2.2250738585072014e-308, 7.0, -7.0, 100.0, 1e-20,
  9007199254740993.0, 4503599627370497.0, 0.9999999999999999, 1.0000000000000002
};
#define ND ((int)(sizeof D / sizeof D[0]))

static double special(int i) {
  switch (i) {
  case 0: return INFINITY;
  case 1: return -INFINITY;
  default: return NAN;
  }
}

static void print_un(const char *name, double (*f)(double), double x) {
  printf("R %s %016llx %016llx\n", name, (unsigned long long)bits64(x),
         (unsigned long long)bits64(f(V(x))));
}

static void print_bin(const char *name, double (*f)(double, double), double x, double y) {
  printf("R %s %016llx %016llx %016llx\n", name, (unsigned long long)bits64(x),
         (unsigned long long)bits64(y), (unsigned long long)bits64(f(V(x), V(y))));
}

static void print_unf(const char *name, float (*f)(float), float x) {
  printf("R %s %08x %08x\n", name, (unsigned)bits32(x), (unsigned)bits32(f(VF(x))));
}

static void print_binf(const char *name, float (*f)(float, float), float x, float y) {
  printf("R %s %08x %08x %08x\n", name, (unsigned)bits32(x), (unsigned)bits32(y),
         (unsigned)bits32(f(VF(x), VF(y))));
}

typedef double (*un_t)(double);
typedef double (*bin_t)(double, double);
typedef float (*unf_t)(float);
typedef float (*binf_t)(float, float);

/* Deterministic generator (PCG-style LCG), identical in every build. */
static uint64_t lcg_state = UINT64_C(0x0123456789abcdef);
static uint64_t lcg(void) {
  lcg_state = lcg_state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return lcg_state;
}
static double unit01(void) { return (double)(lcg() >> 11) * 0x1.0p-53; }
static int irange(int lo, int hi) { return lo + (int)(lcg() % (uint64_t)(hi - lo + 1)); }

/* mono_on / anti_on at ulp level: f(x) <= f(next(x)) (or >= for acos) for
   seeded x and its successor float, in binary64 and binary32. */
enum gen_kind { G_UNIFORM, G_POS_LOG, G_SIGNED_LOG };
struct mono_case {
  const char *name;
  un_t fd;
  unf_t ff;
  enum gen_kind gen;
  double lo, hi;
  int anti;
};

static double gen_x(const struct mono_case *c) {
  switch (c->gen) {
  case G_POS_LOG: return ldexp(1.0 + unit01(), irange(-1074, 1022));
  case G_SIGNED_LOG: return (lcg() & 1 ? -1.0 : 1.0) * ldexp(1.0 + unit01(), irange(-80, 80));
  default: return c->lo + (c->hi - c->lo) * unit01();
  }
}

static long mono_adjacent(const struct mono_case *c, int n, long *fails_f) {
  long fails = 0;
  int i;
  *fails_f = 0;
  for (i = 0; i < n; i++) {
    double x = gen_x(c);
    double y = nextafter(x, INFINITY);
    float xf = (float)x;
    float yf = nextafterf(xf, INFINITY);
    if (x >= c->lo && y <= c->hi && isfinite(x) && isfinite(y)) {
      double a = c->fd(V(x)), b = c->fd(V(y));
      if (c->anti ? !le64(b, a) : !le64(a, b)) fails++;
    }
    if ((double)xf >= c->lo && (double)yf <= c->hi && isfinite(xf) && isfinite(yf)) {
      float af = c->ff(VF(xf)), bf = c->ff(VF(yf));
      if (c->anti ? !le32(bf, af) : !le32(af, bf)) (*fails_f)++;
    }
  }
  return fails;
}

int main(void) {
  static const char *un_names[] = { "exp", "log", "log10", "sqrt", "cos", "sin", "acos", "asin",
                                    "atan", "floor", "ceil", "trunc", "round", "fabs" };
  static const un_t un_fns[] = { exp, log, log10, sqrt, cos, sin, acos, asin, atan, floor, ceil,
                                 trunc, round, fabs };
  static const char *unf_names[] = { "expf", "logf", "log10f", "sqrtf", "cosf", "sinf", "acosf",
                                     "asinf", "atanf", "floorf", "ceilf", "truncf", "roundf", "fabsf" };
  static const unf_t unf_fns[] = { expf, logf, log10f, sqrtf, cosf, sinf, acosf, asinf, atanf,
                                   floorf, ceilf, truncf, roundf, fabsf };
  static const char *bin_names[] = { "pow", "fmod", "atan2" };
  static const bin_t bin_fns[] = { pow, fmod, atan2 };
  static const char *binf_names[] = { "powf", "fmodf", "atan2f" };
  static const binf_t binf_fns[] = { powf, fmodf, atan2f };
  int n_un = (int)(sizeof un_fns / sizeof un_fns[0]);
  int n_bin = (int)(sizeof bin_fns / sizeof bin_fns[0]);
  double all[ND + 3];
  int i, j, k;
  for (i = 0; i < ND; i++) all[i] = D[i];
  for (i = 0; i < 3; i++) all[ND + i] = special(i);

  /* Concrete results. */
  for (k = 0; k < n_un; k++)
    for (i = 0; i < ND + 3; i++) {
      print_un(un_names[k], un_fns[k], all[i]);
      print_unf(unf_names[k], unf_fns[k], (float)all[i]);
    }
  for (k = 0; k < n_bin; k++)
    for (i = 0; i < ND + 3; i++)
      for (j = 0; j < ND + 3; j++) {
        print_bin(bin_names[k], bin_fns[k], all[i], all[j]);
        print_binf(binf_names[k], binf_fns[k], (float)all[i], (float)all[j]);
      }

  /* Premises of the Rocq theorems (FloatBuiltins.v), checked on the libm. */
  {
    long pz = 0, p1 = 0, pn = 0, fn = 0, fa = 0, fb = 0, tr = 0, at = 0, mono = 0;
    long pzf = 0, p1f = 0, fbf = 0, trf = 0;
    const double pi_up = 13176795.0 / 4194304.0;
    const float pi_upf = 13176795.0f / 4194304.0f;
    for (i = 0; i < ND + 3; i++) {
      double a = all[i];
      float af = (float)a;
      /* pow_zero_spec, pow_one_spec */
      if (bits64(pow(V(a), V(0.0))) != bits64(1.0) || bits64(pow(V(a), V(-0.0))) != bits64(1.0)) pz++;
      if (bits64(pow(V(1.0), V(a))) != bits64(1.0)) p1++;
      if (bits32(powf(VF(af), VF(0.0f))) != bits32(1.0f) || bits32(powf(VF(af), VF(-0.0f))) != bits32(1.0f)) pzf++;
      if (bits32(powf(VF(1.0f), VF(af))) != bits32(1.0f)) p1f++;
      /* cos/sin: finite -> [-1, 1], infinite -> NaN */
      if (isfinite(a)) {
        double c = cos(V(a)), s = sin(V(a));
        if (!(le64(-1.0, c) && le64(c, 1.0) && le64(-1.0, s) && le64(s, 1.0))) tr++;
        if (isfinite(af)) {
          float cf = cosf(VF(af)), sf = sinf(VF(af));
          if (!(le32(-1.0f, cf) && le32(cf, 1.0f) && le32(-1.0f, sf) && le32(sf, 1.0f))) trf++;
        }
      } else if (isinf(a)) {
        if (!isnan(cos(V(a))) || !isnan(sin(V(a)))) tr++;
      }
      for (j = 0; j < ND + 3; j++) {
        double c = all[j];
        float cf = (float)c;
        int czero = (c == 0.0);
        /* pow_nan_spec */
        if ((isnan(a) || isnan(c)) && !czero && bits64(a) != bits64(1.0) && !isnan(pow(V(a), V(c)))) pn++;
        /* fmod_nan_spec */
        if ((isnan(a) || isnan(c) || isinf(a) || czero) && !isnan(fmod(V(a), V(c)))) fn++;
        /* fmod_abs_spec */
        if (bits64(fmod(V(a), V(fabs(c)))) != bits64(fmod(V(a), V(c))) && !isnan(fmod(V(a), V(c)))) fa++;
        /* fmod_bound_spec */
        if (isfinite(a) && !isnan(c) && !czero) {
          double r = fmod(V(a), V(c));
          int ok = !signbit(a) ? (le64(0.0, r) && le64(r, fabs(a)) && key64(r) < key64(fabs(c)))
                               : (le64(-fabs(a), r) && le64(r, -0.0) && key64(-fabs(c)) < key64(r));
          if (!ok) fb++;
          if (isfinite(af) && !isnan(cf) && cf != 0.0f) {
            float rf = fmodf(VF(af), VF(cf));
            int okf = !signbit(af) ? (le32(0.0f, rf) && le32(rf, fabsf(af)) && key32(rf) < key32(fabsf(cf)))
                                   : (le32(-fabsf(af), rf) && le32(rf, -0.0f) && key32(-fabsf(cf)) < key32(rf));
            if (!okf) fbf++;
          }
        }
        /* atan2 range against the single-precision pi upper bound */
        if (!isnan(a) && !isnan(c)) {
          double t = atan2(V(a), V(c));
          float tf = atan2f(VF(af), VF(cf));
          if (!(le64(-pi_up, t) && le64(t, pi_up))) at++;
          if (!(le32(-pi_upf, tf) && le32(tf, pi_upf))) at++;
        }
      }
    }
    /* Monotonicity samples of exp, log, atan, asin, acos on sorted grids. */
    for (i = 0; i < 2000; i++) {
      double x0 = -40.0 + i * 0.04, x1 = x0 + 0.04;
      if (!le64(exp(V(x0)), exp(V(x1)))) mono++;
      if (!le64(atan(V(x0)), atan(V(x1)))) mono++;
      if (x0 > 0 && !le64(log(V(x0)), log(V(x1)))) mono++;
      if (x0 > 0 && !le64(log10(V(x0)), log10(V(x1)))) mono++;
    }
    for (i = 0; i < 1000; i++) {
      double x0 = -1.0 + i * 0.002, x1 = x0 + 0.002;
      if (x1 > 1.0) x1 = 1.0;
      if (!le64(asin(V(x0)), asin(V(x1)))) mono++;
      if (!le64(acos(V(x1)), acos(V(x0)))) mono++;
    }
    printf("P pow_zero_spec %ld\n", pz);
    printf("P pow_one_spec %ld\n", p1);
    printf("P pow_nan_spec %ld\n", pn);
    printf("P powf_zero_spec %ld\n", pzf);
    printf("P powf_one_spec %ld\n", p1f);
    printf("P fmod_nan_spec %ld\n", fn);
    printf("P fmod_abs_spec %ld\n", fa);
    printf("P fmod_bound_spec %ld\n", fb);
    printf("P fmodf_bound_spec %ld\n", fbf);
    printf("P cos_sin_range %ld\n", tr);
    printf("P cosf_sinf_range %ld\n", trf);
    printf("P atan2_pi_up_range %ld\n", at);
    printf("P monotone_samples %ld\n", mono);
  }

  /* Ulp-level monotonicity on adjacent floats. */
  {
    static const struct mono_case cases[] = {
      { "exp", exp, expf, G_UNIFORM, -745.0, 709.0, 0 },
      { "log", log, logf, G_POS_LOG, 0.0, 1e308, 0 },
      { "log10", log10, log10f, G_POS_LOG, 0.0, 1e308, 0 },
      { "atan", atan, atanf, G_SIGNED_LOG, -1e300, 1e300, 0 },
      { "asin", asin, asinf, G_UNIFORM, -1.0, 1.0, 0 },
      { "acos", acos, acosf, G_UNIFORM, -1.0, 1.0, 1 },
      { "atan_unit", atan, atanf, G_UNIFORM, -4.0, 4.0, 0 },
      { "exp_unit", exp, expf, G_UNIFORM, -2.0, 2.0, 0 },
    };
    long total = 0;
    int c;
    for (c = 0; c < (int)(sizeof cases / sizeof cases[0]); c++) {
      long ff = 0;
      long fd = mono_adjacent(&cases[c], 200000, &ff);
      printf("M %s %ld %ld\n", cases[c].name, fd, ff);
      total += fd + ff;
    }
    printf("P adjacent_monotone %ld\n", total);
  }

  /* Edge points named in the task: signed zeros, subnormals, special pow/fmod/atan2. */
  printf("R sqrt_neg_zero %016llx\n", (unsigned long long)bits64(sqrt(V(-0.0))));
  printf("R atan2_pz_pz %016llx\n", (unsigned long long)bits64(atan2(V(0.0), V(0.0))));
  printf("R atan2_pz_nz %016llx\n", (unsigned long long)bits64(atan2(V(0.0), V(-0.0))));
  printf("R atan2_nz_pz %016llx\n", (unsigned long long)bits64(atan2(V(-0.0), V(0.0))));
  printf("R atan2_nz_nz %016llx\n", (unsigned long long)bits64(atan2(V(-0.0), V(-0.0))));
  printf("R pow_nan_pz %016llx\n", (unsigned long long)bits64(pow(V(NAN), V(0.0))));
  printf("R pow_one_nan %016llx\n", (unsigned long long)bits64(pow(V(1.0), V(NAN))));
  printf("R pow_nz_neg_odd %016llx\n", (unsigned long long)bits64(pow(V(-0.0), V(-3.0))));
  printf("R fmod_nz_2 %016llx\n", (unsigned long long)bits64(fmod(V(-0.0), V(2.0))));
  printf("R fmod_x_inf %016llx\n", (unsigned long long)bits64(fmod(V(5.0), V(INFINITY))));
  printf("R ceil_neg_half %016llx\n", (unsigned long long)bits64(ceil(V(-0.5))));
  printf("R round_neg_0_4 %016llx\n", (unsigned long long)bits64(round(V(-0.4))));
  printf("R sin_1e20 %016llx\n", (unsigned long long)bits64(sin(V(1e20))));
  printf("R cos_1e20 %016llx\n", (unsigned long long)bits64(cos(V(1e20))));
  printf("R min_subnormal_sq %016llx\n", (unsigned long long)bits64(pow(V(from64(1)), V(2.0))));
  printf("R min_subnormalf_sqrt %08x\n", (unsigned)bits32(sqrtf(VF(from32(1)))));
  printf("R mul_1e20_3 %016llx\n", (unsigned long long)bits64(V(1e-20) * V(3.0)));
  printf("R add_1e10_r %016llx\n",
         (unsigned long long)bits64(V(1e10) + (V(0.1) - (double)VF(0.1f))));
  return 0;
}
