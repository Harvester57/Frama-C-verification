/* Part A ground truth for AcslTyping_core: UB-free C99 facts the model
 * relies on, one fact per line (replayed by diff_probe_extracted.ml).
 *   DIV a b q r       : C99 6.5.5 truncated a / b and a % b (b != 0)
 *   CAST_BOOL v r     : (_Bool)v, C99 6.3.1.2 (r = v != 0)
 *   WRAP k v w        : conversion of v to integer kind k, C99 6.3.1.3
 *                       (unsigned: modular; signed out of range:
 *                       implementation-defined, two's complement on
 *                       gcc/clang x86_64, as Frama-C's default machdep)
 *   XOR a b r         : a ^^ b on C truth values, a or b may be T (\true)
 *                       or F (\false); r = (!!a) != (!!b)
 *   DNE m e r         : x = m*10^e (double); r = (x != m*10^e)
 *   FDEQ m e r        : r = ((double)(float)lit == (double)lit)
 *   DBITS m e s n x   : the double nearest m*10^e is s * n * 2^x
 *   FBITS m e s n x   : the float nearest m*10^e is s * n * 2^x
 * Compiled 4 ways (gcc/clang x -O0/-O2) plus gcc ASan+UBSan; all outputs
 * must be byte-identical. The float facts are read from the object
 * representation (memcpy), no libm. */
#include <stdio.h>
#include <string.h>

struct lit {
  long long m;
  int e;
  double d;
  float f;
};

static const struct lit lits[] = {
  {1, -1, 1e-1, 1e-1f},
  {5, -1, 5e-1, 5e-1f},
  {25, -2, 25e-2, 25e-2f},
  {3, -1, 3e-1, 3e-1f},
  {2, -1, 2e-1, 2e-1f},
  {1, 0, 1e0, 1e0f},
  {7, -3, 7e-3, 7e-3f},
  {1, 1, 1e1, 1e1f},
  {1, -7, 1e-7, 1e-7f},
  {125, -3, 125e-3, 125e-3f},
  {123456789, -4, 123456789e-4, 123456789e-4f},
  {16777217, 0, 16777217e0, 16777217e0f},
  {33554433, 0, 33554433e0, 33554433e0f},
  {9007199254740993LL, 0, 9007199254740993e0, 9007199254740993e0f},
  {1, 22, 1e22, 1e22f},
  {1, 23, 1e23, 1e23f},
};

static volatile double vx;

static void dbits(const struct lit *l) {
  unsigned long long u;
  long long n;
  int ex;
  double d = l->d;
  memcpy(&u, &d, sizeof u);
  ex = (int)((u >> 52) & 0x7FF);
  n = (long long)(u & 0xFFFFFFFFFFFFFULL);
  if (ex == 0) {
    ex = 1;
  } else {
    n += 1LL << 52;
  }
  printf("DBITS %lld %d %d %lld %d\n", l->m, l->e, (u >> 63) ? -1 : 1, n, ex - 1075);
}

static void fbits(const struct lit *l) {
  unsigned int u;
  long long n;
  int ex;
  float f = l->f;
  memcpy(&u, &f, sizeof u);
  ex = (int)((u >> 23) & 0xFF);
  n = (long long)(u & 0x7FFFFFU);
  if (ex == 0) {
    ex = 1;
  } else {
    n += 1LL << 23;
  }
  printf("FBITS %lld %d %d %lld %d\n", l->m, l->e, (u >> 31) ? -1 : 1, n, ex - 150);
}

int main(void) {
  int a, b, v;
  unsigned i;
  static const long long big[] = {
    -4294967297LL, -4294967296LL, -3000000000LL, -2147483649LL, -2147483648LL, -2147483647LL,
    -65537, -65536, -40000, -32769, -32768, -1, 0, 1, 32767, 32768, 40000, 65535, 65536, 65537,
    2147483647LL, 2147483648LL, 3000000000LL, 4294967295LL, 4294967296LL, 4294967297LL};
  for (a = -40; a <= 40; a++) {
    for (b = -9; b <= 9; b++) {
      if (b == 0) continue;
      printf("DIV %d %d %d %d\n", a, b, a / b, a % b);
    }
  }
  for (v = -300; v <= 300; v++) {
    printf("CAST_BOOL %d %d\n", v, (int)(_Bool)v);
    printf("WRAP char %d %d\n", v, (int)(char)v);
    printf("WRAP schar %d %d\n", v, (int)(signed char)v);
    printf("WRAP uchar %d %d\n", v, (int)(unsigned char)v);
  }
  for (i = 0; i < sizeof big / sizeof big[0]; i++) {
    long long w = big[i];
    printf("WRAP bool %lld %d\n", w, (int)(_Bool)w);
    printf("WRAP short %lld %d\n", w, (int)(short)w);
    printf("WRAP ushort %lld %d\n", w, (int)(unsigned short)w);
    printf("WRAP int %lld %d\n", w, (int)w);
    printf("WRAP uint %lld %u\n", w, (unsigned int)w);
    printf("WRAP ulong %lld %lu\n", w, (unsigned long)w);
    printf("WRAP ullong %lld %llu\n", w, (unsigned long long)w);
  }
  for (a = -2; a <= 2; a++) {
    for (b = -2; b <= 2; b++) printf("XOR %d %d %d\n", a, b, (int)((!!a) != (!!b)));
    printf("XOR T %d %d\n", a, (int)(1 != (!!a)));
    printf("XOR %d T %d\n", a, (int)((!!a) != 1));
    printf("XOR F %d %d\n", a, (int)(0 != (!!a)));
    printf("XOR %d F %d\n", a, (int)((!!a) != 0));
  }
  printf("XOR T T %d\n", (int)(1 != 1));
  printf("XOR T F %d\n", (int)(1 != 0));
  printf("XOR F T %d\n", (int)(0 != 1));
  printf("XOR F F %d\n", (int)(0 != 0));
  for (i = 0; i < sizeof lits / sizeof lits[0]; i++) {
    const struct lit *l = &lits[i];
    vx = l->d;
    printf("DNE %lld %d %d\n", l->m, l->e, (int)(vx != l->d));
    printf("FDEQ %lld %d %d\n", l->m, l->e, (int)((double)l->f == l->d));
    dbits(l);
    fbits(l);
  }
  return 0;
}
