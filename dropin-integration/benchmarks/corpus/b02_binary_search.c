/* b02: a sorted symbol table searched with binary search, lower-bound and
 * interpolation-free exponential search. The same keys are looked up many
 * times with identical arguments and an unchanged table (Mem_exec hits). */
#include <stdio.h>
#include "bench.h"

#define TABLE 24

struct entry {
  int key;
  int value;
};

static struct entry table[TABLE];

int hits;
int misses;
long value_sum;
int probe_count;

static void build_table(void)
{
  int i;
  for (i = 0; i < TABLE; i++) {
    table[i].key = 3 * i * i + 7 * i + 1;
    table[i].value = (i * 37) % 101;
  }
}

static int bsearch_key(const struct entry *t, int n, int key)
{
  int lo = 0, hi = n - 1;
  while (lo <= hi) {
    int mid = lo + (hi - lo) / 2;
    probe_count++;
    if (t[mid].key == key)
      return mid;
    if (t[mid].key < key)
      lo = mid + 1;
    else
      hi = mid - 1;
  }
  return -1;
}

static int lower_bound(const struct entry *t, int n, int key)
{
  int lo = 0, hi = n;
  while (lo < hi) {
    int mid = lo + (hi - lo) / 2;
    if (t[mid].key < key)
      lo = mid + 1;
    else
      hi = mid;
  }
  return lo;
}

static int exp_search(const struct entry *t, int n, int key)
{
  int bound = 1;
  int lo, idx;
  while (bound < n && t[bound].key < key)
    bound *= 2;
  lo = bound / 2;
  if (bound > n - 1)
    bound = n - 1;
  idx = bsearch_key(t + lo, bound - lo + 1, key);
  return idx < 0 ? -1 : lo + idx;
}

static int lookup(int key)
{
  int idx = bsearch_key(table, TABLE, key);
  if (idx < 0)
    return -1;
  return table[idx].value;
}

int main(void)
{
  static const int queries[6] = {1, 11, 27, 100, 1561, 1730};
  int round, q, v, lb, e;

  build_table();
  for (round = 0; round < 5; round++) {
    for (q = 0; q < 6; q++) {
      v = lookup(queries[q]);
      if (v < 0) {
        misses++;
      } else {
        /*@ assert 0 <= v < 101; */
        DROPIN_CHECK(0 <= v && v < 101);
        hits++;
        value_sum += v;
      }
    }
  }
  /*@ assert hits + misses == 30; */
  DROPIN_CHECK(hits + misses == 30);

  lb = lower_bound(table, TABLE, 100);
  /*@ assert 0 <= lb <= TABLE; */
  DROPIN_CHECK(0 <= lb && lb <= TABLE);
  /*@ assert lb == 5; */
  DROPIN_CHECK(lb == 5);

  e = exp_search(table, TABLE, table[17].key);
  /*@ assert e == 17; */
  DROPIN_CHECK(e == 17);
  value_sum += e;
  e = exp_search(table, TABLE, 100);
  /*@ assert e == -1; */
  DROPIN_CHECK(e == -1);
  misses -= e;

  printf("ORACLE hits %d\n", hits);
  printf("ORACLE misses %d\n", misses);
  printf("ORACLE value_sum %ld\n", value_sum);
  printf("ORACLE probe_count %d\n", probe_count);
  return 0;
}
