/* b03: small integer linear algebra on 4x4 matrices held in structs:
 * products, transposes, traces, and fraction-free (Bareiss) determinants,
 * whose exact divisions are by the previous pivot. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define DIM 4

struct mat {
  int n;
  long a[DIM][DIM];
};

long det_a;
long det_at;
long trace_ab;
long trace_ba;
long frob;

static void mat_init(struct mat *m, const int src[DIM][DIM])
{
  int i, j;
  m->n = DIM;
  for (i = 0; i < DIM; i++)
    for (j = 0; j < DIM; j++)
      m->a[i][j] = src[i][j];
}

static void mat_mul(const struct mat *x, const struct mat *y, struct mat *r)
{
  int i, j, k;
  r->n = x->n;
  for (i = 0; i < x->n; i++)
    for (j = 0; j < x->n; j++) {
      long s = 0;
      for (k = 0; k < x->n; k++)
        s += x->a[i][k] * y->a[k][j];
      r->a[i][j] = s;
    }
}

static void mat_transpose(const struct mat *x, struct mat *r)
{
  int i, j;
  r->n = x->n;
  for (i = 0; i < x->n; i++)
    for (j = 0; j < x->n; j++)
      r->a[j][i] = x->a[i][j];
}

static long mat_trace(const struct mat *x)
{
  long t = 0;
  int i;
  for (i = 0; i < x->n; i++)
    t += x->a[i][i];
  return t;
}

/* Bareiss elimination on a copy; the leading minors of the inputs used
 * below are all non-zero, so no row exchange is needed. */
static long bareiss_det(const struct mat *x)
{
  long m[DIM][DIM];
  long prev = 1;
  int i, j, k, n = x->n;
  memcpy(m, x->a, sizeof m);
  for (k = 0; k < n - 1; k++) {
    for (i = k + 1; i < n; i++)
      for (j = k + 1; j < n; j++)
        m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) / prev;
    prev = m[k][k];
  }
  return m[n - 1][n - 1];
}

int main(void)
{
  static const int A[DIM][DIM] = {
      {2, 1, 0, 3}, {1, 3, 2, 0}, {0, 2, 4, 1}, {3, 0, 1, 5}};
  static const int B[DIM][DIM] = {
      {1, -2, 0, 1}, {0, 1, 3, -1}, {2, 0, 1, 0}, {-1, 1, 0, 2}};
  struct mat a, b, at, ab, ba;
  int i, j;

  mat_init(&a, A);
  mat_init(&b, B);
  mat_transpose(&a, &at);
  mat_mul(&a, &b, &ab);
  mat_mul(&b, &a, &ba);

  trace_ab = mat_trace(&ab);
  trace_ba = mat_trace(&ba);
  /*@ assert trace_ab == trace_ba; */
  DROPIN_CHECK(trace_ab == trace_ba);

  det_a = bareiss_det(&a);
  det_at = bareiss_det(&at);
  /*@ assert det_a == det_at; */
  DROPIN_CHECK(det_a == det_at);
  /*@ assert at.a[1][0] == a.a[0][1]; */
  DROPIN_CHECK(at.a[1][0] == a.a[0][1]);
  /*@ assert at.n == 4; */
  DROPIN_CHECK(at.n == 4);

  for (i = 0; i < DIM; i++)
    for (j = 0; j < DIM; j++)
      frob += ab.a[i][j] * ab.a[i][j];
  /*@ assert frob >= 0; */
  DROPIN_CHECK(frob >= 0);

  printf("ORACLE det_a %ld\n", det_a);
  printf("ORACLE det_at %ld\n", det_at);
  printf("ORACLE trace_ab %ld\n", trace_ab);
  printf("ORACLE trace_ba %ld\n", trace_ba);
  printf("ORACLE frob %ld\n", frob);
  return 0;
}
