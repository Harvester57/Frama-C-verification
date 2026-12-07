/* b18: per-bucket statistics for a stream of readings: counts, sums,
 * averages, bucket widths and rescaling. Divisors are copies of, or
 * expressions syntactically equal to, values that an earlier test proved
 * non-zero, the pattern that the equality domain tracks. */
#include <stdio.h>
#include "bench.h"

#define BUCKETS 5
#define READINGS 60

struct bucket {
  int count;
  long total;
  int lo;
  int hi;
};

long avg_sum;
int empty_buckets;
long width_sum;
int rescaled;
int last_count;

static void fill(struct bucket *b, int nb)
{
  int i, v, k;
  for (k = 0; k < nb; k++) {
    b[k].count = 0;
    b[k].total = 0;
    b[k].lo = 1000;
    b[k].hi = -1000;
  }
  for (i = 0; i < READINGS; i++) {
    v = (i * 53 + 11) % 97 - 30;
    k = (v + 30) * 4 / 97; /* bucket 0..3: bucket 4 stays empty */
    /*@ assert 0 <= k < 4; */
    DROPIN_CHECK(0 <= k && k < 4);
    b[k].count++;
    b[k].total += v;
    if (v < b[k].lo)
      b[k].lo = v;
    if (v > b[k].hi)
      b[k].hi = v;
  }
}

static long average(const struct bucket *b)
{
  int n = b->count;
  long t = b->total;
  if (b->count > 0)
    return t / n;
  return 0;
}

static long width(const struct bucket *b)
{
  int w = b->hi - b->lo;
  if (b->hi - b->lo > 0)
    return 1000 / w;
  return 0;
}

static int rescale(int value, int count)
{
  int c = count;
  int scaled = 0;
  if (count != 0) {
    scaled = value * 10 / c;
  }
  return scaled;
}

int main(void)
{
  struct bucket b[BUCKETS];
  int k, n;

  fill(b, BUCKETS);
  for (k = 0; k < BUCKETS; k++) {
    if (b[k].count == 0)
      empty_buckets++;
    avg_sum += average(&b[k]);
    width_sum += width(&b[k]);
    rescaled += rescale(100 + k, b[k].count);
  }
  /*@ assert empty_buckets <= BUCKETS; */
  DROPIN_CHECK(empty_buckets <= BUCKETS);
  /*@ assert b[0].count + b[1].count + b[2].count + b[3].count + b[4].count == READINGS; */
  DROPIN_CHECK(b[0].count + b[1].count + b[2].count + b[3].count + b[4].count == READINGS);

  n = b[1].count;
  last_count = n;
  if (n > 0) {
    /*@ assert b[1].count == n; */
    DROPIN_CHECK(b[1].count == n);
    /*@ assert last_count > 0; */
    DROPIN_CHECK(last_count > 0);
    avg_sum += b[1].total / last_count;
  }
  /*@ assert width_sum >= 0; */
  DROPIN_CHECK(width_sum >= 0);

  printf("ORACLE avg_sum %ld\n", avg_sum);
  printf("ORACLE empty_buckets %d\n", empty_buckets);
  printf("ORACLE width_sum %ld\n", width_sum);
  printf("ORACLE rescaled %d\n", rescaled);
  printf("ORACLE last_count %d\n", last_count);
  return 0;
}
