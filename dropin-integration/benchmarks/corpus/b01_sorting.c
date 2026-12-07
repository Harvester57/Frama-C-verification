/* b01: three in-place sorts (bubble, insertion, selection) over copies of
 * the same pseudo-random array. Elements are exchanged through pointers
 * into the array, and the results are compared element by element. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define N 16

int swaps_bubble;
int shifts_insertion;
int checksum;
int sorted_ok;

static void fill(int *a, int n, int seed)
{
  int i;
  for (i = 0; i < n; i++) {
    seed = (seed * 75 + 74) % 65537;
    a[i] = seed % 200 - 100;
    /*@ assert -100 <= a[i] < 100; */
    DROPIN_CHECK(-100 <= a[i] && a[i] < 100);
  }
}

static void swap(int *x, int *y)
{
  int t = *x;
  *x = *y;
  *y = t;
}

static int bubble_sort(int *a, int n)
{
  int i, j, swaps = 0;
  for (i = 0; i < n - 1; i++)
    for (j = 0; j < n - 1 - i; j++)
      if (a[j] > a[j + 1]) {
        swap(&a[j], &a[j + 1]);
        swaps++;
      }
  return swaps;
}

static int insertion_sort(int *a, int n)
{
  int i, j, key, moves = 0;
  for (i = 1; i < n; i++) {
    key = a[i];
    j = i - 1;
    while (j >= 0 && a[j] > key) {
      a[j + 1] = a[j];
      j--;
      moves++;
    }
    a[j + 1] = key;
  }
  return moves;
}

static void selection_sort(int *a, int n)
{
  int i, j, *min;
  for (i = 0; i < n - 1; i++) {
    min = &a[i];
    for (j = i + 1; j < n; j++)
      if (a[j] < *min)
        min = &a[j];
    swap(min, &a[i]);
  }
}

static int is_sorted(const int *a, int n)
{
  int i;
  for (i = 1; i < n; i++)
    if (a[i - 1] > a[i])
      return 0;
  return 1;
}

int main(void)
{
  int base[N], a[N], b[N], c[N];
  int i;

  fill(base, N, 12345);
  memcpy(a, base, sizeof a);
  memcpy(b, base, sizeof b);
  memcpy(c, base, sizeof c);

  swaps_bubble = bubble_sort(a, N);
  shifts_insertion = insertion_sort(b, N);
  selection_sort(c, N);

  /*@ assert swaps_bubble == shifts_insertion; */
  DROPIN_CHECK(swaps_bubble == shifts_insertion);
  /*@ assert swaps_bubble <= N * (N - 1) / 2; */
  DROPIN_CHECK(swaps_bubble <= N * (N - 1) / 2);

  sorted_ok = is_sorted(a, N) + is_sorted(b, N) + is_sorted(c, N)
              + (1 - is_sorted(base, N));
  /*@ assert sorted_ok == 4; */
  DROPIN_CHECK(sorted_ok == 4);
  /*@ assert a[0] <= a[N - 1]; */
  DROPIN_CHECK(a[0] <= a[N - 1]);
  /*@ assert -100 <= a[0] && a[N - 1] < 100; */
  DROPIN_CHECK(-100 <= a[0] && a[N - 1] < 100);

  for (i = 0; i < N; i++) {
    /*@ assert a[i] == c[i]; */
    DROPIN_CHECK(a[i] == c[i]);
    checksum = checksum * 31 % 1000003 + (a[i] + 100) * (i + 1);
  }

  printf("ORACLE swaps_bubble %d\n", swaps_bubble);
  printf("ORACLE shifts_insertion %d\n", shifts_insertion);
  printf("ORACLE checksum %d\n", checksum);
  printf("ORACLE sorted_ok %d\n", sorted_ok);
  return 0;
}
