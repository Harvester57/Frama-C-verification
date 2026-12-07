/* b13: recursive quicksort (Lomuto partition through element pointers)
 * and recursive merge sort with a scratch buffer, over records sorted by
 * key, followed by a recursive binary search over the sorted keys. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define N 12

struct rec {
  int key;
  int payload;
};

int qs_compares;
int ms_compares;
int found_index;
int payload_mix;

static void swap_rec(struct rec *x, struct rec *y)
{
  struct rec t = *x;
  *x = *y;
  *y = t;
}

static int partition(struct rec *a, int lo, int hi)
{
  struct rec *pivot = &a[hi];
  int i = lo, j;
  for (j = lo; j < hi; j++) {
    qs_compares++;
    if (a[j].key < pivot->key) {
      swap_rec(&a[i], &a[j]);
      i++;
    }
  }
  swap_rec(&a[i], &a[hi]);
  return i;
}

static void quicksort(struct rec *a, int lo, int hi)
{
  int p;
  if (lo >= hi)
    return;
  p = partition(a, lo, hi);
  quicksort(a, lo, p - 1);
  quicksort(a, p + 1, hi);
}

static void merge_sort(struct rec *a, struct rec *tmp, int lo, int hi)
{
  int mid, i, j, k;
  if (hi - lo < 1)
    return;
  mid = lo + (hi - lo) / 2;
  merge_sort(a, tmp, lo, mid);
  merge_sort(a, tmp, mid + 1, hi);
  i = lo;
  j = mid + 1;
  k = lo;
  while (i <= mid && j <= hi) {
    ms_compares++;
    if (a[i].key <= a[j].key)
      tmp[k++] = a[i++];
    else
      tmp[k++] = a[j++];
  }
  while (i <= mid)
    tmp[k++] = a[i++];
  while (j <= hi)
    tmp[k++] = a[j++];
  memcpy(&a[lo], &tmp[lo], (size_t)(hi - lo + 1) * sizeof(struct rec));
}

static int rsearch(const struct rec *a, int lo, int hi, int key)
{
  int mid;
  if (lo > hi)
    return -1;
  mid = lo + (hi - lo) / 2;
  if (a[mid].key == key)
    return mid;
  if (a[mid].key < key)
    return rsearch(a, mid + 1, hi, key);
  return rsearch(a, lo, mid - 1, key);
}

int main(void)
{
  struct rec a[N], b[N], tmp[N];
  int i, miss;

  for (i = 0; i < N; i++) {
    a[i].key = (i * 41 + 17) % 53;
    a[i].payload = i;
  }
  memcpy(b, a, sizeof a);
  quicksort(a, 0, N - 1);
  merge_sort(b, tmp, 0, N - 1);

  for (i = 0; i < N; i++) {
    /*@ assert a[i].key == b[i].key; */
    DROPIN_CHECK(a[i].key == b[i].key);
    payload_mix = payload_mix * 3 + b[i].payload;
  }
  /*@ assert a[0].key <= a[N - 1].key; */
  DROPIN_CHECK(a[0].key <= a[N - 1].key);
  /*@ assert 0 <= a[0].key < 53; */
  DROPIN_CHECK(0 <= a[0].key && a[0].key < 53);

  found_index = rsearch(a, 0, N - 1, 17);
  miss = rsearch(a, 0, N - 1, 18);
  /*@ assert miss == -1; */
  DROPIN_CHECK(miss == -1);
  /*@ assert 0 <= found_index < N; */
  DROPIN_CHECK(0 <= found_index && found_index < N);

  printf("ORACLE qs_compares %d\n", qs_compares);
  printf("ORACLE ms_compares %d\n", ms_compares);
  printf("ORACLE found_index %d\n", found_index);
  printf("ORACLE payload_mix %d\n", payload_mix);
  return 0;
}
