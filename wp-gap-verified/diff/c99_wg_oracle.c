/* Part A ground truth for WpGap_core (Stage 49): UB-free C99 facts covering
 * Areas 1-4:
 *   - Area 1: Why3 membytes LE/BE encode/decode, bread_*bits bitfield reads,
 *             integer power and integer square-root floor bounds;
 *   - Area 2: Sigma heap-chunk framing, C99 wpRTE division/shift/signed-arith
 *             overflow guards and exact values;
 *   - Area 3: WP tactical ground truth (TacArray read-over-write, TacBitrange
 *             bit-width bounds, TacBitwised bitwise identities, TacCompound
 *             struct field select-of-update, TacRange interval enumeration,
 *             TacSequence concatenation/indexing);
 *   - Area 4: malloc/free allocation disjointness, Region gcd-sized compound
 *             cell alignment, unstructured goto countdown termination.
 *
 * Output record formats:
 *   ENC_LE w v b0..bk         little-endian bytes of uintW_t v via memcpy
 *   DEC_LE w v                uintW_t decoded back from those LE bytes
 *   ENC_BE w v b0..bk         big-endian bytes of uintW_t v
 *   DEC_BE w v                uintW_t decoded back from those BE bytes
 *   BREAD endian w v          w-bit unsigned integer read from 8-byte buffer
 *   POWINT b e r              exact integer power b^e (e >= 0)
 *   ISQRT x s                 floor(sqrt(x)) = s with s^2 <= x < (s+1)^2
 *   CHKSIG c1 o1 c2 o2 v old preserved  2-chunk heap write/read framing check
 *   RTE_DIV a b ok q r        C99 6.5.5 div/mod safety guard + result
 *   RTE_SHL w x n ok v        C99 6.5.7 unsigned left shift safety + result
 *   RTE_ADD32 a b ok s        C99 signed int32 addition overflow guard + result
 *   RTE_MUL32 a b ok p        C99 signed int32 multiply overflow guard + result
 *   ARRAY len idx val qidx r  TacArray read-over-write select(update(a,idx,val),qidx)
 *   BITRANGE x w in_u in_s    TacBitrange unsigned [0,2^w-1] and signed [-2^(w-1),2^(w-1)-1]
 *   BITWISE x y a o xr nx     TacBitwised 32-bit unsigned &, |, ^, ~
 *   COMPOUND f1 f2 wval qf r  TacCompound struct update/select on 2-field struct
 *   RANGE lo hi x in_r        TacRange membership lo <= x <= hi
 *   SEQ n1 n2 q r             TacSequence concatenation indexing
 *   ALLOC sz1 sz2 disj        malloc/free disjointness of two live blocks
 *   GCDCELL a b g             Region Compound gcd-sized cell stride
 *   GOTO_TERM n steps         unstructured goto countdown with variant n
 *
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror) plus a
 * gcc ASan+UBSan build; all outputs must be byte-identical.
 */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint64_t codec_vals[] = {
    0ULL,
    1ULL,
    2ULL,
    127ULL,
    128ULL,
    255ULL,
    256ULL,
    0x1234ULL,
    0x7FFFULL,
    0x8000ULL,
    0xFFFFULL,
    0x01020304ULL,
    0x7FFFFFFFULL,
    0x80000000ULL,
    0xDEADBEEFULL,
    0xFFFFFFFFULL,
    0x0123456789ABCDEFULL,
    0x8000000000000000ULL,
    0xFFFFFFFFFFFFFFFFULL,
};

static void emit_codec16(uint16_t v) {
  unsigned char le[2], be[2];
  uint16_t back_le = 0;
  uint16_t back_be = 0;
  memcpy(le, &v, 2);
  printf("ENC_LE 16 %u %u %u\n", (unsigned)v, (unsigned)le[0], (unsigned)le[1]);
  memcpy(&back_le, le, 2);
  printf("DEC_LE 16 %u\n", (unsigned)back_le);
  be[0] = le[1];
  be[1] = le[0];
  printf("ENC_BE 16 %u %u %u\n", (unsigned)v, (unsigned)be[0], (unsigned)be[1]);
  back_be = (uint16_t)(((uint16_t)be[0] << 8) | (uint16_t)be[1]);
  printf("DEC_BE 16 %u\n", (unsigned)back_be);
}

static void emit_codec32(uint32_t v) {
  unsigned char le[4], be[4];
  uint32_t back_le = 0;
  uint32_t back_be = 0;
  int i;
  memcpy(le, &v, 4);
  printf("ENC_LE 32 %lu %u %u %u %u\n", (unsigned long)v,
         (unsigned)le[0], (unsigned)le[1], (unsigned)le[2], (unsigned)le[3]);
  memcpy(&back_le, le, 4);
  printf("DEC_LE 32 %lu\n", (unsigned long)back_le);
  for (i = 0; i < 4; i++) be[i] = le[3 - i];
  printf("ENC_BE 32 %lu %u %u %u %u\n", (unsigned long)v,
         (unsigned)be[0], (unsigned)be[1], (unsigned)be[2], (unsigned)be[3]);
  back_be = ((uint32_t)be[0] << 24) | ((uint32_t)be[1] << 16) |
            ((uint32_t)be[2] << 8) | (uint32_t)be[3];
  printf("DEC_BE 32 %lu\n", (unsigned long)back_be);
}

static void emit_codec64(uint64_t v) {
  unsigned char le[8], be[8];
  uint64_t back_le = 0;
  uint64_t back_be = 0;
  int i;
  memcpy(le, &v, 8);
  printf("ENC_LE 64 %llu", (unsigned long long)v);
  for (i = 0; i < 8; i++) printf(" %u", (unsigned)le[i]);
  printf("\n");
  memcpy(&back_le, le, 8);
  printf("DEC_LE 64 %llu\n", (unsigned long long)back_le);
  for (i = 0; i < 8; i++) be[i] = le[7 - i];
  printf("ENC_BE 64 %llu", (unsigned long long)v);
  for (i = 0; i < 8; i++) printf(" %u", (unsigned)be[i]);
  printf("\n");
  for (i = 0; i < 8; i++) back_be = (back_be << 8) | (uint64_t)be[i];
  printf("DEC_BE 64 %llu\n", (unsigned long long)back_be);
}

static void emit_bread(void) {
  static const unsigned char buf[8] = {0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF0};
  int off;
  for (off = 0; off <= 4; off++) {
    uint16_t le16 = (uint16_t)buf[off] | ((uint16_t)buf[off + 1] << 8);
    uint16_t be16 = ((uint16_t)buf[off] << 8) | (uint16_t)buf[off + 1];
    uint32_t le32 = (uint32_t)buf[off] | ((uint32_t)buf[off + 1] << 8) |
                    ((uint32_t)buf[off + 2] << 16) | ((uint32_t)buf[off + 3] << 24);
    uint32_t be32 = ((uint32_t)buf[off] << 24) | ((uint32_t)buf[off + 1] << 16) |
                    ((uint32_t)buf[off + 2] << 8) | (uint32_t)buf[off + 3];
    printf("BREAD le 8 %d %u\n", off, (unsigned)buf[off]);
    printf("BREAD be 8 %d %u\n", off, (unsigned)buf[off]);
    printf("BREAD le 16 %d %u\n", off, (unsigned)le16);
    printf("BREAD be 16 %d %u\n", off, (unsigned)be16);
    printf("BREAD le 32 %d %lu\n", off, (unsigned long)le32);
    printf("BREAD be 32 %d %lu\n", off, (unsigned long)be32);
  }
}

static void emit_math(void) {
  int b, e;
  unsigned int x;
  for (b = -5; b <= 5; b++) {
    long long acc = 1;
    for (e = 0; e <= 8; e++) {
      printf("POWINT %d %d %lld\n", b, e, acc);
      acc *= (long long)b;
    }
  }
  for (x = 0; x <= 200; x++) {
    unsigned int s = 0;
    while ((s + 1u) * (s + 1u) <= x) s++;
    printf("ISQRT %u %u\n", x, s);
  }
}

static void emit_sigma_framing(void) {
  int c1, o1, c2, o2;
  for (c1 = 0; c1 < 2; c1++) {
    for (o1 = 0; o1 < 4; o1++) {
      for (c2 = 0; c2 < 2; c2++) {
        for (o2 = 0; o2 < 4; o2++) {
          int heap[2][4] = {{10, 11, 12, 13}, {20, 21, 22, 23}};
          int old_val = heap[c2][o2];
          int wval = 99;
          heap[c1][o1] = wval;
          printf("CHKSIG %d %d %d %d %d %d %d\n",
                 c1, o1, c2, o2, heap[c2][o2], old_val,
                 (heap[c2][o2] == old_val) ? 1 : 0);
        }
      }
    }
  }
}

static void emit_rte(void) {
  static const int32_t vals[] = {
      0, 1, -1, 2, -2, 7, -7, 100, -100,
      32767, -32768, 65536, -65536,
      INT32_MAX, INT32_MAX - 1, INT32_MIN, INT32_MIN + 1
  };
  size_t i, j, nv = sizeof vals / sizeof vals[0];
  int n;

  for (i = 0; i < nv; i++) {
    for (j = 0; j < nv; j++) {
      int32_t a = vals[i];
      int32_t b = vals[j];
      int ok_div = (b != 0) && !(a == INT32_MIN && b == -1);
      int32_t q = ok_div ? (a / b) : 0;
      int32_t r = ok_div ? (a % b) : 0;
      int64_t sum64 = (int64_t)a + (int64_t)b;
      int ok_add = (sum64 >= (int64_t)INT32_MIN && sum64 <= (int64_t)INT32_MAX);
      int64_t mul64 = (int64_t)a * (int64_t)b;
      int ok_mul = (mul64 >= (int64_t)INT32_MIN && mul64 <= (int64_t)INT32_MAX);
      printf("RTE_DIV %d %d %d %d %d\n", (int)a, (int)b, ok_div, (int)q, (int)r);
      printf("RTE_ADD32 %d %d %d %lld\n", (int)a, (int)b, ok_add,
             ok_add ? (long long)sum64 : 0LL);
      printf("RTE_MUL32 %d %d %d %lld\n", (int)a, (int)b, ok_mul,
             ok_mul ? (long long)mul64 : 0LL);
    }
  }

  for (n = -2; n <= 34; n++) {
    uint32_t x = 0x12345678u;
    int ok = (n >= 0 && n < 32);
    uint32_t res = ok ? (x << n) : 0u;
    printf("RTE_SHL 32 %lu %d %d %lu\n", (unsigned long)x, n, ok, (unsigned long)res);
  }
}

struct pair_s {
  int f0;
  int f1;
};

static void emit_tacticals(void) {
  int idx, qidx, w, lo, hi, x, n1, n2, q;
  static const int64_t br_vals[] = {
      -256, -129, -128, -1, 0, 1, 127, 128, 255, 256, 32767, 32768, 65535, 65536
  };
  static const uint32_t bw_vals[] = {
      0u, 1u, 5u, 0x55u, 0xAAu, 0xFFu, 0x0F0F0F0Fu, 0x80000000u, 0xFFFFFFFFu
  };
  size_t i, j;

  for (idx = 0; idx < 6; idx++) {
    for (qidx = 0; qidx < 6; qidx++) {
      int a[6] = {10, 20, 30, 40, 50, 60};
      int val = 777 + idx;
      a[idx] = val;
      printf("ARRAY 6 %d %d %d %d\n", idx, val, qidx, a[qidx]);
    }
  }

  for (i = 0; i < sizeof br_vals / sizeof br_vals[0]; i++) {
    int64_t v = br_vals[i];
    for (w = 1; w <= 16; w *= 2) {
      int64_t umax = ((int64_t)1 << w) - 1;
      int64_t smin = -((int64_t)1 << (w - 1));
      int64_t smax = ((int64_t)1 << (w - 1)) - 1;
      printf("BITRANGE %lld %d %d %d\n", (long long)v, w,
             (v >= 0 && v <= umax) ? 1 : 0,
             (v >= smin && v <= smax) ? 1 : 0);
    }
  }

  for (i = 0; i < sizeof bw_vals / sizeof bw_vals[0]; i++) {
    for (j = 0; j < sizeof bw_vals / sizeof bw_vals[0]; j++) {
      uint32_t a = bw_vals[i];
      uint32_t b = bw_vals[j];
      printf("BITWISE %lu %lu %lu %lu %lu %lu\n",
             (unsigned long)a, (unsigned long)b,
             (unsigned long)(a & b), (unsigned long)(a | b),
             (unsigned long)(a ^ b), (unsigned long)(uint32_t)(~a));
    }
  }

  for (idx = 0; idx < 2; idx++) {
    for (qidx = 0; qidx < 2; qidx++) {
      struct pair_s s = {11, 22};
      int wval = 99 + idx;
      if (idx == 0) s.f0 = wval;
      else s.f1 = wval;
      printf("COMPOUND 11 22 %d %d %d %d\n", idx, wval, qidx, (qidx == 0) ? s.f0 : s.f1);
    }
  }

  for (lo = -3; lo <= 3; lo += 2) {
    for (hi = lo - 1; hi <= lo + 4; hi++) {
      for (x = lo - 2; x <= hi + 2; x++) {
        printf("RANGE %d %d %d %d\n", lo, hi, x, (lo <= x && x <= hi) ? 1 : 0);
      }
    }
  }

  for (n1 = 0; n1 <= 4; n1++) {
    for (n2 = 0; n2 <= 4; n2++) {
      int s1[4] = {10, 11, 12, 13};
      int s2[4] = {20, 21, 22, 23};
      int cat[8];
      int k;
      for (k = 0; k < n1; k++) cat[k] = s1[k];
      for (k = 0; k < n2; k++) cat[n1 + k] = s2[k];
      for (q = 0; q < n1 + n2; q++) {
        printf("SEQ %d %d %d %d\n", n1, n2, q, cat[q]);
      }
    }
  }
}

static unsigned int gcd_u(unsigned int a, unsigned int b) {
  while (b != 0u) {
    unsigned int t = a % b;
    a = b;
    b = t;
  }
  return a;
}

static int goto_countdown(int n) {
  int steps = 0;
  int v = n;
loop:
  if (v <= 0) goto done;
  v--;
  steps++;
  goto loop;
done:
  return steps;
}

static void emit_area4(void) {
  unsigned int a, b;
  int n;
  size_t s1, s2;

  for (s1 = 1; s1 <= 8; s1 *= 2) {
    for (s2 = 1; s2 <= 8; s2 *= 2) {
      unsigned char *p = (unsigned char *)malloc(s1);
      unsigned char *q = (unsigned char *)malloc(s2);
      int disj = 1;
      size_t i, j;
      if (p == NULL || q == NULL) {
        free(p);
        free(q);
        exit(1);
      }
      for (i = 0; i < s1; i++) p[i] = (unsigned char)i;
      for (j = 0; j < s2; j++) q[j] = (unsigned char)(100u + j);
      for (i = 0; i < s1; i++) {
        for (j = 0; j < s2; j++) {
          if (p + i == q + j) disj = 0;
        }
      }
      printf("ALLOC %lu %lu %d\n", (unsigned long)s1, (unsigned long)s2, disj);
      free(p);
      free(q);
    }
  }

  for (a = 0; a <= 16; a += 2) {
    for (b = 0; b <= 16; b += 2) {
      printf("GCDCELL %u %u %u\n", a, b, gcd_u(a, b));
    }
  }

  for (n = -2; n <= 15; n++) {
    printf("GOTO_TERM %d %d\n", n, goto_countdown(n));
  }
}

int main(void) {
  size_t i;
  for (i = 0; i < sizeof codec_vals / sizeof codec_vals[0]; i++) {
    emit_codec16((uint16_t)codec_vals[i]);
    emit_codec32((uint32_t)codec_vals[i]);
    emit_codec64(codec_vals[i]);
  }
  emit_bread();
  emit_math();
  emit_sigma_framing();
  emit_rte();
  emit_tacticals();
  emit_area4();
  return 0;
}
