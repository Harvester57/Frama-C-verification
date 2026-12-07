/* b17: integer signal analysis: first differences, zero crossings, and
 * slope ratios between sample pairs. Every ratio divides by a difference
 * of samples guarded only by "!= 0" or by an ordering test, so whether the
 * divisor can be zero depends on sign or relational knowledge rather than
 * on the interval of the divisor. */
#include <stdio.h>
#include "bench.h"

#define LEN 40

static int signal_buf[LEN];

int zero_crossings;
int slope_sum;
int ratio_sum;
int pos_deltas;
int neg_deltas;
int span_ratio;

static void synthesize(int *s, int n)
{
  int i, noise, phase = 0, dir = 3;
  for (i = 0; i < n; i++) {
    phase += dir;
    if (phase > 12 || phase < -12)
      dir = -dir;
    noise = (i * 7) % 5 - 2;
    /*@ assert -2 <= noise <= 2; */
    DROPIN_CHECK(-2 <= noise && noise <= 2);
    s[i] = phase + noise;
  }
}

static int slope(const int *s, int i, int j)
{
  int dy = s[j] - s[i];
  int dx = j - i;
  if (dx != 0)
    return dy / dx;
  return 0;
}

static int delta_ratio(int a, int b, int c)
{
  int d = b - a;
  if (d != 0)
    return (c - b) * 10 / d;
  return 0;
}

static int span_scale(int lo, int hi, int v)
{
  if (hi > lo)
    return (v - lo) * 100 / (hi - lo);
  return 0;
}

int main(void)
{
  int i, d, lo, hi;

  synthesize(signal_buf, LEN);
  lo = signal_buf[0];
  hi = signal_buf[0];
  for (i = 1; i < LEN; i++) {
    d = signal_buf[i] - signal_buf[i - 1];
    if (d > 0)
      pos_deltas++;
    else if (d < 0)
      neg_deltas++;
    if ((signal_buf[i] < 0) != (signal_buf[i - 1] < 0))
      zero_crossings++;
    if (signal_buf[i] < lo)
      lo = signal_buf[i];
    if (signal_buf[i] > hi)
      hi = signal_buf[i];
  }
  /*@ assert lo <= hi; */
  DROPIN_CHECK(lo <= hi);
  /*@ assert pos_deltas + neg_deltas <= LEN - 1; */
  DROPIN_CHECK(pos_deltas + neg_deltas <= LEN - 1);

  for (i = 0; i + 3 < LEN; i += 3) {
    slope_sum += slope(signal_buf, i, i + 3);
    slope_sum += slope(signal_buf, i, i);
    ratio_sum += delta_ratio(signal_buf[i], signal_buf[i + 1], signal_buf[i + 2]);
  }
  ratio_sum += delta_ratio(5, 5, 7); /* flat segment: no ratio */
  span_ratio = span_scale(lo, hi, signal_buf[LEN / 2]) + span_scale(hi, lo, 0);
  /*@ assert 0 <= span_ratio <= 100; */
  DROPIN_CHECK(0 <= span_ratio && span_ratio <= 100);

  d = signal_buf[LEN - 1] - signal_buf[LEN - 2];
  if (d != 0) {
    /*@ assert d != 0; */
    DROPIN_CHECK(d != 0);
    ratio_sum += 1000 / d;
  }
  /*@ assert zero_crossings >= 1; */
  DROPIN_CHECK(zero_crossings >= 1);

  printf("ORACLE zero_crossings %d\n", zero_crossings);
  printf("ORACLE slope_sum %d\n", slope_sum);
  printf("ORACLE ratio_sum %d\n", ratio_sum);
  printf("ORACLE pos_deltas %d\n", pos_deltas);
  printf("ORACLE neg_deltas %d\n", neg_deltas);
  printf("ORACLE span_ratio %d\n", span_ratio);
  return 0;
}
