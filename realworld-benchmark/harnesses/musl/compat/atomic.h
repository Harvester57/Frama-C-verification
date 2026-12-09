#ifndef REALWORLD_MUSL_ATOMIC_H
#define REALWORLD_MUSL_ATOMIC_H

#include <stdint.h>

#ifndef a_barrier
#define a_barrier() do { } while (0)
#endif

static inline int a_clz_64(uint64_t x) {
  int n = 64;
  uint64_t y = x >> 32;
  if (y != 0) { n -= 32; x = y; }
  y = x >> 16;
  if (y != 0) { n -= 16; x = y; }
  y = x >> 8;
  if (y != 0) { n -= 8; x = y; }
  y = x >> 4;
  if (y != 0) { n -= 4; x = y; }
  y = x >> 2;
  if (y != 0) { n -= 2; x = y; }
  y = x >> 1;
  if (y != 0) return n - 2;
  return n - (int)x;
}

#endif /* REALWORLD_MUSL_ATOMIC_H */
