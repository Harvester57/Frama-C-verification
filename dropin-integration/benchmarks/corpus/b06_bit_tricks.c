/* b06: bit manipulation kernels on 32-bit words: population count (two
 * ways), bit reversal, rotations, Gray code round trips, parity, leading
 * zero count, and a small bitset used as a sieve of Eratosthenes. */
#include <stdint.h>
#include <stdio.h>
#include "bench.h"

#define SIEVE 128

unsigned pop_total;
unsigned rev_xor;
unsigned gray_errors;
int prime_count;
int clz_total;

static unsigned popcount_loop(uint32_t x)
{
  unsigned c = 0;
  while (x != 0u) {
    x &= x - 1u;
    c++;
  }
  return c;
}

static unsigned popcount_swar(uint32_t x)
{
  x = x - ((x >> 1) & 0x55555555u);
  x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0Fu;
  return (unsigned)((x * 0x01010101u) >> 24);
}

static uint32_t reverse_bits(uint32_t x)
{
  uint32_t r = 0;
  int i;
  for (i = 0; i < 32; i++) {
    r = (r << 1) | (x & 1u);
    x >>= 1;
  }
  return r;
}

static uint32_t rotl(uint32_t x, unsigned k)
{
  k &= 31u;
  if (k == 0u)
    return x;
  return (x << k) | (x >> (32u - k));
}

static uint32_t to_gray(uint32_t x) { return x ^ (x >> 1); }

static uint32_t from_gray(uint32_t g)
{
  uint32_t x = g;
  while (g >>= 1)
    x ^= g;
  return x;
}

static int clz32(uint32_t x)
{
  int n = 0;
  if (x == 0u)
    return 32;
  while ((x & 0x80000000u) == 0u) {
    x <<= 1;
    n++;
  }
  return n;
}

static void sieve(uint32_t bits[SIEVE / 32])
{
  int i, j;
  for (i = 0; i < SIEVE / 32; i++)
    bits[i] = 0xFFFFFFFFu;
  bits[0] &= ~3u;
  for (i = 2; i * i < SIEVE; i++)
    if (bits[i / 32] & (1u << (i % 32)))
      for (j = i * i; j < SIEVE; j += i)
        bits[j / 32] &= ~(1u << (j % 32));
}

int main(void)
{
  static const uint32_t words[6] = {0u, 1u, 0xF0F0F0F0u, 0x12345678u,
                                    0x80000001u, 0xFFFFFFFFu};
  uint32_t bits[SIEVE / 32];
  unsigned a, b;
  int i;

  for (i = 0; i < 6; i++) {
    a = popcount_loop(words[i]);
    b = popcount_swar(words[i]);
    /*@ assert b <= 255; */
    DROPIN_CHECK(b <= 255);
    /*@ assert a == b; */
    DROPIN_CHECK(a == b);
    /*@ assert a <= 32; */
    DROPIN_CHECK(a <= 32);
    pop_total += a;
    rev_xor ^= reverse_bits(words[i]) ^ rotl(words[i], (unsigned)i * 5u);
    gray_errors += (unsigned)(from_gray(to_gray(words[i])) != words[i]);
    clz_total += clz32(words[i]);
  }
  /*@ assert gray_errors == 0; */
  DROPIN_CHECK(gray_errors == 0);
  /*@ assert 0 <= clz_total <= 192; */
  DROPIN_CHECK(0 <= clz_total && clz_total <= 192);

  sieve(bits);
  for (i = 0; i < SIEVE; i++)
    prime_count += (int)((bits[i / 32] >> (i % 32)) & 1u);
  /*@ assert prime_count == 31; */
  DROPIN_CHECK(prime_count == 31);

  printf("ORACLE pop_total %u\n", pop_total);
  printf("ORACLE rev_xor %u\n", rev_xor);
  printf("ORACLE gray_errors %u\n", gray_errors);
  printf("ORACLE prime_count %d\n", prime_count);
  printf("ORACLE clz_total %d\n", clz_total);
  return 0;
}
