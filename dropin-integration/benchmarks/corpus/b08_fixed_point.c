/* b08: Q16.16 fixed-point arithmetic: multiplication and division through
 * 64-bit intermediates, a Newton square root, a damped spring simulation,
 * and signed scaling whose divisor's sign is fixed by a branch. */
#include <stdint.h>
#include <stdio.h>
#include "bench.h"

typedef int32_t fix;

#define FIX_ONE 65536
#define TO_FIX(n) ((fix)((n) * FIX_ONE))

int sqrt_sum;
int spring_pos;
int spring_vel;
int scaled_total;
int sign_flips;

static fix fix_mul(fix a, fix b)
{
  return (fix)(((int64_t)a * (int64_t)b) / FIX_ONE);
}

static fix fix_div(fix a, fix b)
{
  return (fix)(((int64_t)a * FIX_ONE) / b);
}

static fix fix_sqrt(fix v)
{
  fix x = v > FIX_ONE ? v / 2 : FIX_ONE;
  int it;
  for (it = 0; it < 12; it++)
    x = (x + fix_div(v, x)) / 2;
  return x;
}

/* Divides by selector * magnitude, where the selector is -1, 0 or +1; a
 * zero divisor (neutral selector) leaves the value unscaled. Only the
 * "!= 0" test separates the divisor from zero. */
static int signed_scale(int value, int selector, int magnitude)
{
  int divisor = selector * magnitude;
  if (divisor != 0)
    return value / divisor;
  return value;
}

int main(void)
{
  fix pos = TO_FIX(10), vel = 0;
  const fix k = FIX_ONE / 4;      /* spring stiffness 0.25 */
  const fix damp = FIX_ONE / 16;  /* damping 0.0625 */
  const fix dt = FIX_ONE / 8;     /* time step 0.125 */
  fix prev = pos;
  int i, mag;

  for (i = 1; i <= 8; i++) {
    fix r = fix_sqrt(TO_FIX(i * i));
    /*@ assert r > 0; */
    DROPIN_CHECK(r > 0);
    sqrt_sum += (r + FIX_ONE / 2) / FIX_ONE;
  }
  /*@ assert sqrt_sum == 36; */
  DROPIN_CHECK(sqrt_sum == 36);

  for (i = 0; i < 64; i++) {
    fix acc = -fix_mul(k, pos) - fix_mul(damp, vel);
    vel += fix_mul(acc, dt);
    pos += fix_mul(vel, dt);
    if ((pos < 0) != (prev < 0))
      sign_flips++;
    prev = pos;
  }
  spring_pos = pos;
  spring_vel = vel;
  /*@ assert -TO_FIX(10) < spring_pos < TO_FIX(10); */
  DROPIN_CHECK(-TO_FIX(10) < spring_pos && spring_pos < TO_FIX(10));

  mag = 1;
  for (i = 0; i < 20; i++) {
    mag = mag * 3 % 17 + 1;
    scaled_total += signed_scale(1000 + i, i % 3 - 1, mag);
  }
  /*@ assert mag >= 1; */
  DROPIN_CHECK(mag >= 1);

  printf("ORACLE sqrt_sum %d\n", sqrt_sum);
  printf("ORACLE spring_pos %d\n", spring_pos);
  printf("ORACLE spring_vel %d\n", spring_vel);
  printf("ORACLE scaled_total %d\n", scaled_total);
  printf("ORACLE sign_flips %d\n", sign_flips);
  return 0;
}
