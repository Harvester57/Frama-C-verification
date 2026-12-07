/* b11: classic recursive integer functions (Fibonacci, Euclid's gcd,
 * fast exponentiation, digit sums, binomial coefficients). Fibonacci and
 * binomial recursion call the same arguments many times, which exercises
 * Eva's Mem_exec cache when recursive calls are unrolled. */
#include <stdio.h>
#include "bench.h"

int fib_total;
int gcd_total;
long pow_total;
unsigned digit_total;
int binom_total;

static int fib(int n)
{
  if (n < 2)
    return n;
  return fib(n - 1) + fib(n - 2);
}

static int gcd(int a, int b)
{
  if (b == 0)
    return a;
  return gcd(b, a % b);
}

static long ipow(long base, int e)
{
  long half;
  if (e == 0)
    return 1;
  half = ipow(base, e / 2);
  if (e % 2 == 0)
    return half * half;
  return half * half * base;
}

static unsigned digit_sum(unsigned v)
{
  if (v < 10u)
    return v;
  return (v % 10u) + digit_sum(v / 10u);
}

static int binom(int n, int k)
{
  if (k == 0 || k == n)
    return 1;
  return binom(n - 1, k - 1) + binom(n - 1, k);
}

int main(void)
{
  static const int pairs[4][2] = {{84, 36}, {270, 192}, {17, 5}, {1071, 462}};
  int i;
  int f;

  for (i = 0; i <= 10; i++) {
    f = fib(i);
    fib_total += f;
  }
  /*@ assert fib_total == 143; */
  DROPIN_CHECK(fib_total == 143);

  for (i = 0; i < 4; i++) {
    int g = gcd(pairs[i][0], pairs[i][1]);
    /*@ assert g >= 1; */
    DROPIN_CHECK(g >= 1);
    gcd_total += g;
  }

  pow_total = ipow(3, 7) + ipow(2, 10) + ipow(-2, 5);
  /*@ assert pow_total == 2187 + 1024 - 32; */
  DROPIN_CHECK(pow_total == 2187 + 1024 - 32);

  digit_total = digit_sum(987654321u) + digit_sum(1000u) + digit_sum(7u);

  for (i = 0; i <= 6; i++)
    binom_total += binom(6, i);
  /*@ assert binom_total == 64; */
  DROPIN_CHECK(binom_total == 64);
  /*@ assert digit_total > 0; */
  DROPIN_CHECK(digit_total > 0);

  printf("ORACLE fib_total %d\n", fib_total);
  printf("ORACLE gcd_total %d\n", gcd_total);
  printf("ORACLE pow_total %ld\n", pow_total);
  printf("ORACLE digit_total %u\n", digit_total);
  printf("ORACLE binom_total %d\n", binom_total);
  return 0;
}
