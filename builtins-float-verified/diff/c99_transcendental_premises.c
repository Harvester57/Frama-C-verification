/* C99 libm check of the premises behind the precise cos / sin and pow
 * transformers of BuiltinsFloat_core:
 *
 *   FloatBuiltins.cos_sin_shape   sin non-decreasing on [-sec, sec]; cos
 *                                 non-decreasing on [-sec, -0], non-increasing
 *                                 on [+0, sec], cos(-0) = cos(+0)
 *                                 (sec = 13176796 * 2^-24, upstream
 *                                 cos_sin_security);
 *   FloatBuiltins.atan2_mono_spec atan2 separately monotone (in either
 *                                 direction) in its second argument, and in
 *                                 its first argument on each closed
 *                                 half-plane (binary64 only);
 *   FloatFmod.fmod_neg_spec,      fmod(-x, y) = -fmod(x, y), and fmod(x, y) = x
 *   FloatFmod.fmod_small_spec     when |x| < |y| (binary64 and binary32);
 *   FloatPow.pow_mono_spec        pow separately monotone (in either
 *                                 direction) on [+0, +inf] x (non-NaN), on
 *                                 [-inf, -0] x (even integers and infinities)
 *                                 with non-negative results, on [-inf, -0] x
 *                                 (odd integers) with non-positive results,
 *                                 and the F.10.4.4 values on [-inf, -0] x
 *                                 (finite non-integers).
 *
 * Built 6 ways by run_premises.sh (gcc and clang at -O0 and -O2 with -lm, and
 * gcc and clang with ASan+UBSan); the six outputs must be byte-identical.
 * Every input goes through a volatile so that no compiler folds a libm call.
 * Output lines:
 *   N <premise> <checks>        number of checks performed
 *   P <premise> <violations>    must be 0
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t bits64(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static uint32_t bits32(float x) { uint32_t u; memcpy(&u, &x, sizeof u); return u; }

/* Total order of FvalVerified: -0 < +0. */
static int64_t key64(double x) {
  int64_t b = (int64_t)bits64(x);
  return b >= 0 ? b : (int64_t)(b ^ INT64_MAX);
}
static int32_t key32(float x) {
  int32_t b = (int32_t)bits32(x);
  return b >= 0 ? b : (int32_t)(b ^ INT32_MAX);
}

static volatile double vd;
static volatile float vf;
static double V(double x) { vd = x; return vd; }
static float VF(float x) { vf = x; return vf; }

static uint64_t rng = 88172645463325252ULL;
static uint64_t lcg(void) {
  rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
  return rng >> 11;
}
static double unit01(void) { return (double)(lcg() & ((1ULL << 52) - 1)) / 4503599627370496.0; }
static int irange(int lo, int hi) { return lo + (int)(lcg() % (uint64_t)(hi - lo + 1)); }
/* One random call per statement: C leaves the evaluation order of operands
   unspecified, and gcc and clang differ. */
static double rsign(void) { return (lcg() & 1) ? -1.0 : 1.0; }
static double rmag(int lo, int hi) { double m = 1.0 + unit01(); int e = irange(lo, hi); return ldexp(m, e); }
static float rmagf(int lo, int hi) { float m = 1.0f + (float)unit01(); int e = irange(lo, hi); return ldexpf(m, e); }

#define MAXN 8192

typedef struct { double v[MAXN]; int n; } set64;
typedef struct { float v[MAXN]; int n; } set32;

static void add64(set64 *s, double x) { if (s->n < MAXN && !isnan(x)) s->v[s->n++] = x; }
static void add32(set32 *s, float x) { if (s->n < MAXN && !isnan(x)) s->v[s->n++] = x; }

static int cmp64(const void *a, const void *b) {
  int64_t x = key64(*(const double *)a), y = key64(*(const double *)b);
  return (x > y) - (x < y);
}
static int cmp32(const void *a, const void *b) {
  int32_t x = key32(*(const float *)a), y = key32(*(const float *)b);
  return (x > y) - (x < y);
}
static void sort64(set64 *s) {
  int i, k = 0;
  qsort(s->v, (size_t)s->n, sizeof s->v[0], cmp64);
  for (i = 0; i < s->n; i++)
    if (k == 0 || key64(s->v[i]) != key64(s->v[k - 1])) s->v[k++] = s->v[i];
  s->n = k;
}
static void sort32(set32 *s) {
  int i, k = 0;
  qsort(s->v, (size_t)s->n, sizeof s->v[0], cmp32);
  for (i = 0; i < s->n; i++)
    if (k == 0 || key32(s->v[i]) != key32(s->v[k - 1])) s->v[k++] = s->v[i];
  s->n = k;
}

/* A sequence is monotone in either direction (total order), with no NaN. */
static int not_monotone64(const double *r, int n) {
  int i, up = 0, down = 0;
  for (i = 0; i < n; i++) if (isnan(r[i])) return 1;
  for (i = 0; i + 1 < n; i++) {
    if (key64(r[i]) < key64(r[i + 1])) up = 1;
    if (key64(r[i]) > key64(r[i + 1])) down = 1;
  }
  return up && down;
}
static int not_monotone32(const float *r, int n) {
  int i, up = 0, down = 0;
  for (i = 0; i < n; i++) if (isnan(r[i])) return 1;
  for (i = 0; i + 1 < n; i++) {
    if (key32(r[i]) < key32(r[i + 1])) up = 1;
    if (key32(r[i]) > key32(r[i + 1])) down = 1;
  }
  return up && down;
}

static double rbuf64[MAXN];
static float rbuf32[MAXN];

/* pow(., y) along xs for every y of ys, and pow(x, .) along ys for every x of xs.
   sign: 0 none, 1 results >= +0, -1 results <= -0. */
static void boxes64(const set64 *xs, const set64 *ys, int sign, long *checks, long *viol) {
  int i, j;
  for (j = 0; j < ys->n; j++) {
    for (i = 0; i < xs->n; i++) {
      double r = pow(V(xs->v[i]), V(ys->v[j]));
      rbuf64[i] = r;
      if (sign > 0 && !(key64(0.0) <= key64(r))) (*viol)++;
      if (sign < 0 && !(key64(r) <= key64(-0.0))) (*viol)++;
    }
    *viol += not_monotone64(rbuf64, xs->n);
    *checks += xs->n;
  }
  for (i = 0; i < xs->n; i++) {
    for (j = 0; j < ys->n; j++) rbuf64[j] = pow(V(xs->v[i]), V(ys->v[j]));
    *viol += not_monotone64(rbuf64, ys->n);
    *checks += ys->n;
  }
}
static void boxes32(const set32 *xs, const set32 *ys, int sign, long *checks, long *viol) {
  int i, j;
  for (j = 0; j < ys->n; j++) {
    for (i = 0; i < xs->n; i++) {
      float r = powf(VF(xs->v[i]), VF(ys->v[j]));
      rbuf32[i] = r;
      if (sign > 0 && !(key32(0.0f) <= key32(r))) (*viol)++;
      if (sign < 0 && !(key32(r) <= key32(-0.0f))) (*viol)++;
    }
    *viol += not_monotone32(rbuf32, xs->n);
    *checks += xs->n;
  }
  for (i = 0; i < xs->n; i++) {
    for (j = 0; j < ys->n; j++) rbuf32[j] = powf(VF(xs->v[i]), VF(ys->v[j]));
    *viol += not_monotone32(rbuf32, ys->n);
    *checks += ys->n;
  }
}

/* atan2(., c) along a half-plane sequence for every c of cs, and atan2(a, .)
   along cs for every a of the half-plane. */
static void atan2_boxes(const set64 *as, const set64 *cs, long *checks, long *viol) {
  int i, j;
  for (j = 0; j < cs->n; j++) {
    for (i = 0; i < as->n; i++) rbuf64[i] = atan2(V(as->v[i]), V(cs->v[j]));
    *viol += not_monotone64(rbuf64, as->n);
    *checks += as->n;
  }
  for (i = 0; i < as->n; i++) {
    for (j = 0; j < cs->n; j++) rbuf64[j] = atan2(V(as->v[i]), V(cs->v[j]));
    *viol += not_monotone64(rbuf64, cs->n);
    *checks += cs->n;
  }
}

static set64 xpos, xneg, yall, yeven, yodd, ynonint;
static set32 xposf, xnegf, yallf, yevenf, yoddf, ynonintf;

static void build_sets(void) {
  static const double edge[] = {
    0.0, 4.9406564584124654e-324, 1e-310, 2.2250738585072014e-308, 1e-300, 1e-100, 1e-10,
    0.125, 0.25, 0.5, 0.9999999999999999, 1.0, 1.0000000000000002, 1.5, 2.0, 3.0, 10.0,
    1e10, 1e100, 1e300, 1.7976931348623157e308, INFINITY
  };
  static const double yedge[] = {
    0.0, 4.9406564584124654e-324, 1e-300, 1e-10, 0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 7.0,
    100.5, 1023.0, 1024.0, 1024.5, 1025.0, 1075.0, 1e10, 4503599627370495.5,
    9007199254740991.0, 1e20, 1e300, 1.7976931348623157e308, INFINITY
  };
  int i;
  for (i = 0; i < (int)(sizeof edge / sizeof edge[0]); i++) { add64(&xpos, edge[i]); add64(&xneg, -edge[i]); }
  for (i = 0; i < 1200; i++) {
    double x = rmag(-1074, 1023);
    add64(&xpos, x); add64(&xpos, nextafter(x, INFINITY));
    add64(&xneg, -x); add64(&xneg, -nextafter(x, INFINITY));
  }
  for (i = 0; i < 400; i++) {
    double x = 0.5 + 1.5 * unit01();
    add64(&xpos, x); add64(&xpos, nextafter(x, INFINITY));
    add64(&xneg, -x); add64(&xneg, -nextafter(x, INFINITY));
  }
  for (i = 0; i < (int)(sizeof yedge / sizeof yedge[0]); i++) { add64(&yall, yedge[i]); add64(&yall, -yedge[i]); }
  for (i = 0; i < 300; i++) {
    double sg = rsign();
    double y = sg * rmag(-60, 70);
    add64(&yall, y); add64(&yall, nextafter(y, INFINITY));
  }
  /* even integers and infinities */
  add64(&yeven, INFINITY); add64(&yeven, -INFINITY); add64(&yeven, 0.0); add64(&yeven, -0.0);
  add64(&yeven, 1.7976931348623157e308); add64(&yeven, -1.7976931348623157e308);
  add64(&yeven, 9007199254740992.0); add64(&yeven, -9007199254740992.0);
  add64(&yeven, 1e20); add64(&yeven, -1e20);
  for (i = 0; i < 300; i++) {
    double k = 2.0 * (double)irange(-1048576, 1048576);
    add64(&yeven, k);
    {
      double m = rmag(53, 1023);
      add64(&yeven, m * rsign());
    }
  }
  /* odd integers */
  add64(&yodd, 9007199254740991.0); add64(&yodd, -9007199254740991.0);
  add64(&yodd, 4503599627370497.0); add64(&yodd, -4503599627370497.0);
  for (i = 0; i < 600; i++) {
    double k = 2.0 * (double)irange(-1048576, 1048576) + 1.0;
    add64(&yodd, k);
  }
  for (i = 0; i < 100; i++) {
    double k = 2.0 * (double)(int64_t)(unit01() * 4503599627370495.0) + 1.0;
    add64(&yodd, k); add64(&yodd, -k);
  }
  /* finite non-integers */
  add64(&ynonint, 0.5); add64(&ynonint, -0.5); add64(&ynonint, 2.5); add64(&ynonint, -2.5);
  add64(&ynonint, 4.9406564584124654e-324); add64(&ynonint, -4.9406564584124654e-324);
  add64(&ynonint, 4503599627370495.5); add64(&ynonint, -4503599627370495.5);
  for (i = 0; i < 300; i++) {
    double sg = rsign();
    double y = sg * rmag(-1074, 51);
    if (floor(y) != y) add64(&ynonint, y);
  }
  sort64(&xpos); sort64(&xneg); sort64(&yall); sort64(&yeven); sort64(&yodd); sort64(&ynonint);
  /* binary32 sets */
  for (i = 0; i < xpos.n; i++) { add32(&xposf, (float)xpos.v[i]); add32(&xnegf, (float)xneg.v[i]); }
  for (i = 0; i < 400; i++) {
    float x = rmagf(-149, 127);
    add32(&xposf, x); add32(&xposf, nextafterf(x, INFINITY));
    add32(&xnegf, -x); add32(&xnegf, -nextafterf(x, INFINITY));
  }
  for (i = 0; i < yall.n; i++) add32(&yallf, (float)yall.v[i]);
  for (i = 0; i < yeven.n; i++)
    if (fabs(yeven.v[i]) > 16777216.0 || fmod(yeven.v[i], 2.0) == 0.0) add32(&yevenf, (float)yeven.v[i]);
  for (i = 0; i < yodd.n; i++)
    if (fabs(yodd.v[i]) < 16777216.0) add32(&yoddf, (float)yodd.v[i]);
  add32(&yoddf, 16777215.0f); add32(&yoddf, -16777215.0f);
  for (i = 0; i < ynonint.n; i++) {
    float y = (float)ynonint.v[i];
    if (floorf(y) != y && y != 0.0f) add32(&ynonintf, y);
  }
  sort32(&xposf); sort32(&xnegf); sort32(&yallf); sort32(&yevenf); sort32(&yoddf); sort32(&ynonintf);
}

static long nonint64(long *checks) {
  long v = 0;
  int i, j;
  for (i = 0; i < xneg.n; i++)
    for (j = 0; j < ynonint.n; j++) {
      double x = xneg.v[i], y = ynonint.v[j], r = pow(V(x), V(y));
      (*checks)++;
      if (isinf(x)) {
        if (y < 0 ? bits64(r) != bits64(0.0) : bits64(r) != bits64(INFINITY)) v++;
      } else if (x == 0.0) {
        if (y < 0 ? bits64(r) != bits64(INFINITY) : bits64(r) != bits64(0.0)) v++;
      } else if (!isnan(r)) v++;
    }
  return v;
}

static long nonint32(long *checks) {
  long v = 0;
  int i, j;
  for (i = 0; i < xnegf.n; i++)
    for (j = 0; j < ynonintf.n; j++) {
      float x = xnegf.v[i], y = ynonintf.v[j], r = powf(VF(x), VF(y));
      (*checks)++;
      if (isinf(x)) {
        if (y < 0 ? bits32(r) != bits32(0.0f) : bits32(r) != bits32(INFINITY)) v++;
      } else if (x == 0.0f) {
        if (y < 0 ? bits32(r) != bits32(INFINITY) : bits32(r) != bits32(0.0f)) v++;
      } else if (!isnan(r)) v++;
    }
  return v;
}

/* fmod(-x, y) = -fmod(x, y) (bitwise) and fmod(x, y) = x for finite x,
   |x| < |y| (FloatFmod.fmod_neg_spec, fmod_small_spec). */
static long fmod_specs64(long *checks) {
  long v = 0;
  int i, j;
  for (i = 0; i < xpos.n; i++)
    for (j = 0; j < yall.n; j++) {
      double x = xpos.v[i], y = yall.v[j], r = fmod(V(x), V(y)), rn = fmod(V(-x), V(y));
      (*checks)++;
      if (isnan(r) != isnan(rn) || (!isnan(r) && bits64(rn) != bits64(-r))) v++;
      if (isfinite(x) && fabs(x) < fabs(y) && bits64(r) != bits64(x)) v++;
      if (isfinite(x) && fabs(x) < fabs(y) && bits64(rn) != bits64(-x)) v++;
    }
  return v;
}

static long fmod_specs32(long *checks) {
  long v = 0;
  int i, j;
  for (i = 0; i < xposf.n; i++)
    for (j = 0; j < yallf.n; j++) {
      float x = xposf.v[i], y = yallf.v[j], r = fmodf(VF(x), VF(y)), rn = fmodf(VF(-x), VF(y));
      (*checks)++;
      if (isnan(r) != isnan(rn) || (!isnan(r) && bits32(rn) != bits32(-r))) v++;
      if (isfinite(x) && fabsf(x) < fabsf(y) && bits32(r) != bits32(x)) v++;
      if (isfinite(x) && fabsf(x) < fabsf(y) && bits32(rn) != bits32(-x)) v++;
    }
  return v;
}

/* cos_sin_shape on adjacent floats of [-sec, sec] and on a sorted grid. */
static long cos_sin64(long *checks) {
  const double sec = 13176796.0 / 16777216.0;
  long v = 0;
  int i;
  if (bits64(cos(V(-0.0))) != bits64(cos(V(0.0)))) v++;
  for (i = 0; i < 400000; i++) {
    double x;
    if (i & 1) x = -sec + 2.0 * sec * unit01();
    else { double sg = rsign(); x = sg * rmag(-1074, -1); }
    double y = nextafter(x, INFINITY);
    if (x == 0.0 && !signbit(x)) continue;
    if (!(-sec <= x && y <= sec)) continue;
    (*checks)++;
    if (!(key64(sin(V(x))) <= key64(sin(V(y))))) v++;
    if (y <= 0.0 && signbit(y)) { if (!(key64(cos(V(x))) <= key64(cos(V(y))))) v++; }
    else if (x >= 0.0 && !signbit(x)) { if (!(key64(cos(V(y))) <= key64(cos(V(x))))) v++; }
  }
  return v;
}

static long cos_sin32(long *checks) {
  const float sec = 13176796.0f / 16777216.0f;
  long v = 0;
  int i;
  if (bits32(cosf(VF(-0.0f))) != bits32(cosf(VF(0.0f)))) v++;
  for (i = 0; i < 400000; i++) {
    float x;
    if (i & 1) x = -sec + 2.0f * sec * (float)unit01();
    else { float sg = (float)rsign(); x = sg * rmagf(-149, -1); }
    float y = nextafterf(x, INFINITY);
    if (x == 0.0f && !signbit(x)) continue;
    if (!(-sec <= x && y <= sec)) continue;
    (*checks)++;
    if (!(key32(sinf(VF(x))) <= key32(sinf(VF(y))))) v++;
    if (y <= 0.0f && signbit(y)) { if (!(key32(cosf(VF(x))) <= key32(cosf(VF(y))))) v++; }
    else if (x >= 0.0f && !signbit(x)) { if (!(key32(cosf(VF(y))) <= key32(cosf(VF(x))))) v++; }
  }
  return v;
}

int main(void) {
  long c, v;
  build_sets();
  printf("S xpos %d xneg %d yall %d yeven %d yodd %d ynonint %d\n",
         xpos.n, xneg.n, yall.n, yeven.n, yodd.n, ynonint.n);
  printf("S xposf %d xnegf %d yallf %d yevenf %d yoddf %d ynonintf %d\n",
         xposf.n, xnegf.n, yallf.n, yevenf.n, yoddf.n, ynonintf.n);
  c = 0; v = 0; boxes64(&xpos, &yall, 0, &c, &v);
  printf("N pow_pos_spec %ld\nP pow_pos_spec %ld\n", c, v);
  c = 0; v = 0; boxes64(&xneg, &yeven, 1, &c, &v);
  printf("N pow_neg_even_spec %ld\nP pow_neg_even_spec %ld\n", c, v);
  c = 0; v = 0; boxes64(&xneg, &yodd, -1, &c, &v);
  printf("N pow_neg_odd_spec %ld\nP pow_neg_odd_spec %ld\n", c, v);
  c = 0; v = nonint64(&c);
  printf("N pow_nonint_spec %ld\nP pow_nonint_spec %ld\n", c, v);
  c = 0; v = 0; boxes32(&xposf, &yallf, 0, &c, &v);
  printf("N powf_pos_spec %ld\nP powf_pos_spec %ld\n", c, v);
  c = 0; v = 0; boxes32(&xnegf, &yevenf, 1, &c, &v);
  printf("N powf_neg_even_spec %ld\nP powf_neg_even_spec %ld\n", c, v);
  c = 0; v = 0; boxes32(&xnegf, &yoddf, -1, &c, &v);
  printf("N powf_neg_odd_spec %ld\nP powf_neg_odd_spec %ld\n", c, v);
  c = 0; v = nonint32(&c);
  printf("N powf_nonint_spec %ld\nP powf_nonint_spec %ld\n", c, v);
  c = 0; v = 0; atan2_boxes(&xpos, &yall, &c, &v); atan2_boxes(&xneg, &yall, &c, &v);
  printf("N atan2_mono_spec %ld\nP atan2_mono_spec %ld\n", c, v);
  c = 0; v = fmod_specs64(&c);
  printf("N fmod_neg_small_spec %ld\nP fmod_neg_small_spec %ld\n", c, v);
  c = 0; v = fmod_specs32(&c);
  printf("N fmodf_neg_small_spec %ld\nP fmodf_neg_small_spec %ld\n", c, v);
  c = 0; v = cos_sin64(&c);
  printf("N cos_sin_shape %ld\nP cos_sin_shape %ld\n", c, v);
  c = 0; v = cos_sin32(&c);
  printf("N cosf_sinf_shape %ld\nP cosf_sinf_shape %ld\n", c, v);
  return 0;
}
