/* Part A of the LogicEvalExt_core differential suite: the concrete C99
   facts that the model and the live reproducers rely on.  Every input is
   read through a volatile object so that no compiler folds it; NaN is
   printed by class only.  Each output line is "key value". */

#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static volatile double vd[] = {0.0, -0.0, 1.0, -1.0, 0.5, -2.5, 1e308, -1e308,
                               4.9e-324, -4.9e-324, DBL_MAX, -DBL_MAX, 3.0, 1e-5};
static volatile float vf[] = {0.0f, -0.0f, 1.0f, -1.0f, 0.5f, FLT_MAX, -FLT_MAX, 1e-40f};
static volatile int vzero = 0;

static void classify(const char *tag, int i, double x) {
  printf("%s_%d finite=%d nan=%d inf=%d sign=%d posinf=%d neginf=%d\n", tag, i,
         isfinite(x) ? 1 : 0, isnan(x) ? 1 : 0, isinf(x) ? 1 : 0,
         signbit(x) ? 1 : 0, (isinf(x) && !signbit(x)) ? 1 : 0,
         (isinf(x) && signbit(x)) ? 1 : 0);
}

int main(void) {
  size_t i;
  /* 1. Classification of doubles, including overflowing products. */
  for (i = 0; i < sizeof vd / sizeof vd[0]; i++) {
    double x = vd[i];
    classify("dbl", (int)i, x);
    classify("dbl_x2", (int)i, x * 2.0);
  }
  for (i = 0; i < sizeof vf / sizeof vf[0]; i++) {
    float x = vf[i];
    classify("flt", (int)i, (double)x);
    classify("flt_x2", (int)i, (double)(x * 2.0f));
  }
  {
    double z = vd[0] / vd[0];  /* 0/0: NaN */
    double inf = vd[10] * 2.0; /* overflow: +inf */
    classify("nan", 0, z);
    classify("inf", 0, inf);
    classify("minf", 0, -inf);
  }
  /* 2. Signed zeros compare equal and order as equal. */
  printf("zero_eq %d\n", (vd[0] == vd[1]) ? 1 : 0);
  printf("zero_le %d %d\n", (vd[0] <= vd[1]) ? 1 : 0, (vd[1] <= vd[0]) ? 1 : 0);
  printf("zero_sign %d %d\n", signbit(vd[0]) ? 1 : 0, signbit(vd[1]) ? 1 : 0);
  /* 3. The body of the extremum witness: i / 2.0 is exact, max is 19/2. */
  {
    int k;
    double m = -1.0;
    for (k = vzero; k <= 19 + vzero; k++) {
      double v = (double)k / 2.0;
      if (v > m) m = v;
    }
    printf("max_half_twice %d\n", (int)(m * 2.0));
  }
  /* 4. The offsetmap of the under-approximation witness. */
  {
    int ia[16];
    unsigned char one = 1;
    int k;
    memset(ia, 0, sizeof ia);
    ia[0] = 7 + vzero;
    ia[1] = 7 + vzero;
    memcpy((unsigned char *)ia + 6, &one, 1);
    for (k = 0; k <= 9; k++) printf("under_partial_ia_%d %d\n", k, ia[k]);
  }
  {
    int ia[16];
    int k;
    memset(ia, 0, sizeof ia);
    ia[0] = 7 + vzero;
    ia[1] = 7 + vzero;
    ia[2] = 7 + vzero;
    for (k = 0; k <= 9; k++) {
      int v;
      memcpy(&v, (unsigned char *)ia + 6 * k, sizeof v);
      printf("under_stride_%d %d\n", k, v);
    }
  }
  /* 5. Lifetime: a block obtained from malloc and released. */
  {
    int *p = malloc(sizeof *p);
    if (p == NULL) return 1;
    *p = 1 + vzero;
    printf("malloc_value %d\n", *p);
    free(p);
    printf("freed 1\n");
  }
  /* 6. Behaviors: with a == b the assumes a != b never holds. */
  {
    int a, never = 0;
    for (a = vzero; a <= 1; a++) {
      int b = a;
      if (a != b) never = 1;
    }
    printf("assumes_ne_never %d\n", never ? 0 : 1);
  }
  /* 7. The body of the use-spec witness changes the global. */
  {
    int g = vzero, old = g;
    g++;
    printf("use_spec_post %d\n", (g == old) ? 1 : 0);
  }
  return 0;
}
