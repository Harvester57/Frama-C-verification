/* b12: recursive search and divide-and-conquer: towers of Hanoi with an
 * explicit peg state, permutation enumeration by backtracking, N-queens on
 * a 5x5 board, and a recursive maximum-subarray computation. */
#include <stdio.h>
#include "bench.h"

#define DISKS 5
#define PERM 4
#define QUEENS 5

int hanoi_moves;
int perm_count;
int queen_solutions;
int max_subarray;
unsigned perm_signature;

static int pegs[3];

static void hanoi(int n, int from, int to, int via)
{
  if (n == 0)
    return;
  hanoi(n - 1, from, via, to);
  pegs[from]--;
  pegs[to]++;
  hanoi_moves++;
  hanoi(n - 1, via, to, from);
}

static void permute(int *a, int k, int n)
{
  int i, t;
  if (k == n) {
    perm_count++;
    perm_signature = perm_signature * 31u
                     + (unsigned)(a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]);
    return;
  }
  for (i = k; i < n; i++) {
    t = a[k]; a[k] = a[i]; a[i] = t;
    permute(a, k + 1, n);
    t = a[k]; a[k] = a[i]; a[i] = t;
  }
}

static int safe(const int *cols, int row, int col)
{
  int r, d;
  for (r = 0; r < row; r++) {
    d = cols[r] - col;
    if (d == 0 || d == row - r || d == r - row)
      return 0;
  }
  return 1;
}

static int queens(int *cols, int row)
{
  int c, n = 0;
  if (row == QUEENS)
    return 1;
  for (c = 0; c < QUEENS; c++)
    if (safe(cols, row, c)) {
      cols[row] = c;
      n += queens(cols, row + 1);
    }
  return n;
}

static int max3(int a, int b, int c)
{
  int m = a > b ? a : b;
  return m > c ? m : c;
}

static int max_cross(const int *a, int lo, int mid, int hi)
{
  int i, s = 0, left = a[mid], right = a[mid + 1];
  for (i = mid; i >= lo; i--) {
    s += a[i];
    if (s > left) left = s;
  }
  s = 0;
  for (i = mid + 1; i <= hi; i++) {
    s += a[i];
    if (s > right) right = s;
  }
  return left + right;
}

static int max_sub(const int *a, int lo, int hi)
{
  int mid;
  if (lo == hi)
    return a[lo];
  mid = lo + (hi - lo) / 2;
  return max3(max_sub(a, lo, mid), max_sub(a, mid + 1, hi),
              max_cross(a, lo, mid, hi));
}

int main(void)
{
  int perm[PERM] = {1, 2, 3, 4};
  int cols[QUEENS];
  static const int series[10] = {3, -7, 4, -1, 5, -9, 2, 6, -3, 1};

  pegs[0] = DISKS;
  hanoi(DISKS, 0, 2, 1);
  /*@ assert hanoi_moves == 31; */
  DROPIN_CHECK(hanoi_moves == 31);
  /*@ assert pegs[2] == DISKS; */
  DROPIN_CHECK(pegs[2] == DISKS);

  permute(perm, 0, PERM);
  /*@ assert perm_count == 24; */
  DROPIN_CHECK(perm_count == 24);
  /*@ assert perm[0] == 1 && perm[3] == 4; */
  DROPIN_CHECK(perm[0] == 1 && perm[3] == 4);

  queen_solutions = queens(cols, 0);
  /*@ assert queen_solutions == 10; */
  DROPIN_CHECK(queen_solutions == 10);

  max_subarray = max_sub(series, 0, 9);
  /*@ assert max_subarray >= 6; */
  DROPIN_CHECK(max_subarray >= 6);

  printf("ORACLE hanoi_moves %d\n", hanoi_moves);
  printf("ORACLE perm_count %d\n", perm_count);
  printf("ORACLE queen_solutions %d\n", queen_solutions);
  printf("ORACLE max_subarray %d\n", max_subarray);
  printf("ORACLE perm_signature %u\n", perm_signature);
  return 0;
}
