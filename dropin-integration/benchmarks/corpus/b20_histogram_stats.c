/* b20: descriptive statistics from a histogram: mean, integer variance,
 * median by cumulative counts, mode, and per-bin shares. Dataset sizes are
 * computed, so every division is by a count whose positivity is only
 * known from a preceding test or from how it was accumulated. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define BINS 10
#define SAMPLES 90

struct histogram {
  int bins[BINS];
  int total;
  long sum;
  long sum_sq;
};

int mean_value;
long variance_value;
int median_bin;
int mode_bin;
int share_checksum;

static void hist_init(struct histogram *h)
{
  memset(h->bins, 0, sizeof h->bins);
  h->total = 0;
  h->sum = 0;
  h->sum_sq = 0;
}

static void hist_add(struct histogram *h, int v)
{
  int b = v / 10;
  if (b >= BINS)
    b = BINS - 1;
  h->bins[b]++;
  h->total++;
  h->sum += v;
  h->sum_sq += (long)v * v;
}

static int hist_mean(const struct histogram *h)
{
  int n = h->total;
  if (h->total > 0)
    return (int)(h->sum / n);
  return 0;
}

static long hist_variance(const struct histogram *h, int mean)
{
  int n = h->total;
  if (h->total <= 1)
    return 0;
  return (h->sum_sq - (long)n * mean * mean) / (n - 1);
}

static int hist_median_bin(const struct histogram *h)
{
  int b, acc = 0;
  for (b = 0; b < BINS - 1; b++) {
    acc += h->bins[b];
    if (2 * acc >= h->total)
      break;
  }
  return b;
}

static int hist_mode_bin(const struct histogram *h)
{
  int b, best = 0;
  for (b = 1; b < BINS; b++)
    if (h->bins[b] > h->bins[best])
      best = b;
  return best;
}

int main(void)
{
  struct histogram h, empty;
  int i, v, b, share;

  hist_init(&h);
  hist_init(&empty);
  for (i = 0; h.total < SAMPLES && h.sum < 4500; i++) {
    v = (i * i * 7 + i * 13) % 101 + (i % 3) * 9;
    hist_add(&h, v);
  }
  /*@ assert 0 < h.total <= SAMPLES; */
  DROPIN_CHECK(0 < h.total && h.total <= SAMPLES);

  mean_value = hist_mean(&h) + hist_mean(&empty);
  /*@ assert 0 <= mean_value <= 118; */
  DROPIN_CHECK(0 <= mean_value && mean_value <= 118);
  variance_value = hist_variance(&h, mean_value) + hist_variance(&empty, 0);
  /*@ assert variance_value >= 0; */
  DROPIN_CHECK(variance_value >= 0);

  median_bin = hist_median_bin(&h) + hist_median_bin(&empty);
  mode_bin = hist_mode_bin(&h);
  /*@ assert 0 <= mode_bin < BINS; */
  DROPIN_CHECK(0 <= mode_bin && mode_bin < BINS);

  for (b = 0; b < BINS; b++) {
    if (h.bins[b] > 0) {
      share = h.total / h.bins[b];
      share_checksum = (share_checksum * 7 + share) % 100003;
    }
  }
  /*@ assert share_checksum >= 0; */
  DROPIN_CHECK(share_checksum >= 0);

  printf("ORACLE mean_value %d\n", mean_value);
  printf("ORACLE variance_value %ld\n", variance_value);
  printf("ORACLE median_bin %d\n", median_bin);
  printf("ORACLE mode_bin %d\n", mode_bin);
  printf("ORACLE share_checksum %d\n", share_checksum);
  return 0;
}
