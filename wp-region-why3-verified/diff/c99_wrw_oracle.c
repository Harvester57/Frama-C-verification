/* Part A ground truth for WpRegionWhy3_core: UB-free C99 facts that the
 * Why3 theory models (cint, cdiv, cbits, memaddr, membytes, vlist) rely on.
 *   DIV a b q r            C99 6.5.5 truncated / and % on int (b != 0, no INT_MIN / -1)
 *   CONV w u x v           (uintW_t)x, C99 6.3.1.3p2 (modular, fully defined)
 *   CONV w s x v           (intW_t)x, C99 6.3.1.3p3: implementation-defined when x is
 *                          out of range; gcc and clang on x86_64 reduce modulo 2^W
 *                          (two's complement), which is the behaviour printed here
 *   SHL w x n v / SHR w x n v   unsigned shifts by an in-range count (0 <= n < w)
 *   AND|OR|XOR w x y v / NOT w x v   unsigned bitwise ops in width w
 *   ANDS|ORS|XORS x y v / NOTS x v   bitwise ops on signed int (two's complement
 *                          representation, implementation-defined but universal here)
 *   BIT x k b              bit k of an unsigned 64-bit value
 *   ENC w v b0 .. bk       little-endian bytes of uintW_t v obtained with memcpy into
 *                          an unsigned char[] (x86_64 host byte order)
 *   DEC w v                the same bytes memcpy'd back into a uintW_t
 *   SEP same o1 l1 o2 l2 s i   byte ranges [o1,o1+l1) and [o2,o2+l2) of one array
 *                          (same = 1) or of two distinct arrays (same = 0): s = 1 iff no
 *                          byte address is shared, i = 1 iff every byte of the first is
 *                          a byte of the second (address equality only, no relational
 *                          comparison of unrelated pointers)
 *   VALID size o n v       every index of [o, o+n) lies in an object of size bytes
 *   MCPY to so size t0 .. t15   memcpy(t + to, s + so, size) on two 16-byte arrays with
 *                          fixed initial contents; the 16 resulting bytes of t
 *   VREP n k x0 .. xk-1 : r0 ..   the k-element pattern repeated n times
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror) plus a
 * gcc ASan+UBSan build; all outputs must be byte-identical. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const long long conv_vals[] = {0LL,
                                      1LL,
                                      -1LL,
                                      127LL,
                                      128LL,
                                      -128LL,
                                      -129LL,
                                      255LL,
                                      256LL,
                                      -255LL,
                                      -256LL,
                                      32767LL,
                                      32768LL,
                                      -32768LL,
                                      -32769LL,
                                      65535LL,
                                      65536LL,
                                      70000LL,
                                      -70000LL,
                                      2147483647LL,
                                      2147483648LL,
                                      -2147483647LL - 1LL,
                                      -2147483649LL,
                                      4294967295LL,
                                      4294967296LL,
                                      123456789012LL,
                                      -123456789012LL,
                                      LLONG_MAX,
                                      LLONG_MIN,
                                      LLONG_MIN + 1LL,
                                      0x0123456789ABCDEFLL,
                                      -0x0123456789ABCDEFLL};

static const unsigned long long bit_vals[] = {0ULL,
                                              1ULL,
                                              2ULL,
                                              3ULL,
                                              0xFFULL,
                                              0x8000ULL,
                                              0xDEADBEEFULL,
                                              0x7FFFFFFFULL,
                                              0x80000000ULL,
                                              0xFFFFFFFFULL,
                                              0x0123456789ABCDEFULL,
                                              0x8000000000000000ULL,
                                              0xFFFFFFFFFFFFFFFFULL};

static const int sint_vals[] = {0, 1, -1, 5, -6, 0x55, -0x56, 1000, -1000, INT_MAX, INT_MIN, 0x0F0F0F0F, -0x0F0F0F10};

static void conv(long long x) {
  printf("CONV 8 u %lld %u\n", x, (unsigned)(unsigned char)x);
  printf("CONV 16 u %lld %u\n", x, (unsigned)(unsigned short)x);
  printf("CONV 32 u %lld %u\n", x, (unsigned)(uint32_t)x);
  printf("CONV 64 u %lld %llu\n", x, (unsigned long long)x);
  printf("CONV 8 s %lld %d\n", x, (int)(signed char)x);
  printf("CONV 16 s %lld %d\n", x, (int)(short)x);
  printf("CONV 32 s %lld %d\n", x, (int)(int32_t)x);
  printf("CONV 64 s %lld %lld\n", x, (long long)(int64_t)x);
}

static void enc16(uint16_t v) {
  unsigned char b[2];
  uint16_t back;
  memcpy(b, &v, sizeof v);
  printf("ENC 16 %u %u %u\n", (unsigned)v, b[0], b[1]);
  memcpy(&back, b, sizeof back);
  printf("DEC 16 %u\n", (unsigned)back);
}

static void enc32(uint32_t v) {
  unsigned char b[4];
  uint32_t back;
  memcpy(b, &v, sizeof v);
  printf("ENC 32 %lu %u %u %u %u\n", (unsigned long)v, b[0], b[1], b[2], b[3]);
  memcpy(&back, b, sizeof back);
  printf("DEC 32 %lu\n", (unsigned long)back);
}

static void enc64(uint64_t v) {
  unsigned char b[8];
  uint64_t back;
  int i;
  memcpy(b, &v, sizeof v);
  printf("ENC 64 %llu", (unsigned long long)v);
  for (i = 0; i < 8; i++) printf(" %u", b[i]);
  printf("\n");
  memcpy(&back, b, sizeof back);
  printf("DEC 64 %llu\n", (unsigned long long)back);
}

/* Byte-level overlap and inclusion of two ranges, by address equality. */
static void sep(int same, int o1, int l1, int o2, int l2) {
  static unsigned char a[16], b[16];
  const unsigned char *p = a + o1;
  const unsigned char *q = (same ? a : b) + o2;
  int i, j, shared = 0, incl = 1;
  for (i = 0; i < l1; i++) {
    int found = 0;
    for (j = 0; j < l2; j++) {
      if (p + i == q + j) found = 1;
    }
    if (found) shared = 1;
    else incl = 0;
  }
  printf("SEP %d %d %d %d %d %d %d\n", same, o1, l1, o2, l2, !shared, incl);
}

static void mcpy(int to, int so, int size) {
  unsigned char t[16], s[16];
  int i;
  for (i = 0; i < 16; i++) {
    t[i] = (unsigned char)((i * 7 + 3) & 0xFF);
    s[i] = (unsigned char)((i * 13 + 200) & 0xFF);
  }
  memcpy(t + to, s + so, (size_t)size);
  printf("MCPY %d %d %d", to, so, size);
  for (i = 0; i < 16; i++) printf(" %u", t[i]);
  printf("\n");
}

int main(void) {
  int a, b, i, j, k, n;
  size_t c;

  for (a = -40; a <= 40; a++) {
    for (b = -9; b <= 9; b++) {
      if (b == 0) continue;
      printf("DIV %d %d %d %d\n", a, b, a / b, a % b);
    }
  }
  {
    const int big[] = {INT_MAX, INT_MAX - 1, INT_MIN, INT_MIN + 1};
    const int divs[] = {1, -1, 2, -2, 3, -3, 7, -7, 1000, -1000};
    for (i = 0; i < 4; i++) {
      for (j = 0; j < 10; j++) {
        if (big[i] == INT_MIN && divs[j] == -1) continue;
        printf("DIV %d %d %d %d\n", big[i], divs[j], big[i] / divs[j], big[i] % divs[j]);
      }
    }
  }

  for (c = 0; c < sizeof conv_vals / sizeof conv_vals[0]; c++) conv(conv_vals[c]);
  for (n = -300; n <= 300; n += 7) conv((long long)n);

  for (c = 0; c < sizeof bit_vals / sizeof bit_vals[0]; c++) {
    unsigned long long x = bit_vals[c];
    uint32_t x32 = (uint32_t)x;
    for (k = 0; k < 64; k++) {
      printf("SHL 64 %llu %d %llu\n", x, k, x << k);
      printf("SHR 64 %llu %d %llu\n", x, k, x >> k);
      printf("BIT %llu %d %d\n", x, k, (int)((x >> k) & 1ULL));
    }
    for (k = 0; k < 32; k += 3) {
      printf("SHL 32 %lu %d %lu\n", (unsigned long)x32, k, (unsigned long)(uint32_t)(x32 << k));
      printf("SHR 32 %lu %d %lu\n", (unsigned long)x32, k, (unsigned long)(x32 >> k));
    }
    printf("NOT 64 %llu %llu\n", x, ~x);
    printf("NOT 32 %lu %lu\n", (unsigned long)x32, (unsigned long)(uint32_t)~x32);
    for (j = 0; j < (int)(sizeof bit_vals / sizeof bit_vals[0]); j++) {
      unsigned long long y = bit_vals[j];
      printf("AND 64 %llu %llu %llu\n", x, y, x & y);
      printf("OR 64 %llu %llu %llu\n", x, y, x | y);
      printf("XOR 64 %llu %llu %llu\n", x, y, x ^ y);
    }
  }
  for (i = 0; i < (int)(sizeof sint_vals / sizeof sint_vals[0]); i++) {
    int x = sint_vals[i];
    printf("NOTS %d %d\n", x, ~x);
    for (j = 0; j < (int)(sizeof sint_vals / sizeof sint_vals[0]); j++) {
      int y = sint_vals[j];
      printf("ANDS %d %d %d\n", x, y, x & y);
      printf("ORS %d %d %d\n", x, y, x | y);
      printf("XORS %d %d %d\n", x, y, x ^ y);
    }
  }

  for (c = 0; c < sizeof bit_vals / sizeof bit_vals[0]; c++) {
    enc16((uint16_t)bit_vals[c]);
    enc32((uint32_t)bit_vals[c]);
    enc64((uint64_t)bit_vals[c]);
  }

  for (a = 0; a <= 1; a++) {
    for (i = 0; i < 8; i++) {
      for (j = 0; j <= 4; j++) {
        for (k = 0; k < 8; k++) {
          for (n = 0; n <= 4; n++) sep(a, i, j, k, n);
        }
      }
    }
  }

  for (n = 0; n <= 8; n++) {
    for (i = 0; i <= 8; i++) {
      for (j = 0; j <= 10; j++) {
        int inside = 1;
        for (k = i; k < i + j; k++) {
          if (k >= n) inside = 0;
        }
        printf("VALID %d %d %d %d\n", n, i, j, inside);
      }
    }
  }

  for (i = 0; i <= 8; i++) {
    for (j = 0; j <= 8; j++) {
      for (n = 0; n <= 8; n++) mcpy(i, j, n);
    }
  }

  {
    const unsigned pat[3] = {7u, 0u, 255u};
    unsigned out[3 * 5];
    for (k = 1; k <= 3; k++) {
      for (n = 0; n <= 5; n++) {
        for (i = 0; i < n; i++) {
          for (j = 0; j < k; j++) out[i * k + j] = pat[j];
        }
        printf("VREP %d %d", n, k);
        for (j = 0; j < k; j++) printf(" %u", pat[j]);
        printf(" :");
        for (i = 0; i < n * k; i++) printf(" %u", out[i]);
        printf("\n");
      }
    }
  }
  return 0;
}
