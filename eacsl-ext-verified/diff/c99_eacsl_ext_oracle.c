/* UB-free C99 ground-truth oracle for EacslExt_core (Stage 44, Part A).
 * Compiled 4 ways (gcc/clang x -O0/-O2) and under gcc ASan+UBSan.
 * Emits deterministic FACT, CONTRACT, AT_IDX, ARITH, BTREE, TEMP, LIBC records. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int bitset_get(const unsigned char *bs, int idx) {
  return (bs[idx / 8] & (unsigned char)(1u << (idx % 8))) ? 1 : 0;
}

static void bitset_set(unsigned char *bs, int idx, int v) {
  if (v) {
    bs[idx / 8] |= (unsigned char)(1u << (idx % 8));
  } else {
    bs[idx / 8] &= (unsigned char)~(1u << (idx % 8));
  }
}

static int partial_count_verified(const unsigned char *bs, const int *clause, int n) {
  int res = 0;
  for (int i = 0; res < 2 && i < n; ++i) {
    res += bitset_get(bs, clause[i]);
  }
  return res;
}

static int partial_count_upstream(const unsigned char *bs, const int *clause, int n) {
  int res = 0;
  for (int i = 0; i < 2 && i < n; ++i) {
    res += bitset_get(bs, clause[i]);
  }
  return res;
}

static int bt_separated(int64_t a1, int64_t s1, int64_t a2, int64_t s2) {
  return (s1 <= 0) || (s2 <= 0) || (a1 + s1 <= a2) || (a2 + s2 <= a1);
}

static int bt_init_bounds_ok(int64_t base, int64_t bsz, int64_t addr, int64_t qsz) {
  if (qsz <= 0) return 1;
  if (addr < base || addr >= base + bsz) return 0;
  return (qsz <= bsz - (addr - base)) ? 1 : 0;
}

static int strncat_src_ok_c99(const char *buf, int buf_len, int n) {
  for (int i = 0; i < n && i < buf_len; ++i) {
    if (buf[i] == '\0') return 1;
  }
  return (n <= buf_len) ? 1 : 0;
}

int main(void) {
  /* 1. Contract bitset and saturating partial count facts */
  {
    unsigned char bs[2] = {0, 0};
    bitset_set(bs, 0, 1);
    bitset_set(bs, 1, 1);
    int clause3[3] = {2, 1, 0};
    int ver = partial_count_verified(bs, clause3, 3);
    int up = partial_count_upstream(bs, clause3, 3);
    printf("FACT contract_partial_count_ver_is_2 %d\n", ver == 2);
    printf("FACT contract_partial_count_up_misses_b1 %d\n", up == 1);

    /* All 16 masks over 4 behaviors for 3-element partial clause [2,1,0] */
    for (int mask = 0; mask < 16; ++mask) {
      unsigned char mbs[1] = {0};
      for (int b = 0; b < 4; ++b) bitset_set(mbs, b, (mask >> b) & 1);
      int c_ver = partial_count_verified(mbs, clause3, 3);
      int c_up = partial_count_upstream(mbs, clause3, 3);
      printf("CONTRACT %d %d %d\n", mask, c_ver, c_up);
    }
  }

  /* 2. Multi-variable \at flat array indexing (row-major vs transposed) */
  {
    int ok_2x3 = 1;
    int mismatch_up = 0;
    for (int m = 1; m <= 6; ++m) {
      for (int n = 1; n <= 6; ++n) {
        int all_match = 1;
        int up_match = 1;
        for (int i = 0; i < m; ++i) {
          for (int j = 0; j < n; ++j) {
            int w_ver = i * n + j;
            int r_ver = i * n + j;
            int w_up = j * m + i;
            if (w_ver != r_ver) all_match = 0;
            if (w_up != r_ver) up_match = 0;
          }
        }
        if (m == 2 && n == 3) {
          ok_2x3 = all_match;
          mismatch_up = !up_match;
        }
        printf("AT_IDX %d %d %d %d\n", m, n, all_match, up_match);
      }
    }
    printf("FACT at_multivar_row_major_ok %d\n", ok_2x3);
    printf("FACT at_multivar_transpose_fails_2x3 %d\n", mismatch_up);
  }

  /* 3. C99 unsigned wrap (logic_fn_memo_ival) & usual arithmetic conversion (interlang) */
  {
    uint32_t u = UINT32_MAX;
    uint32_t wrapped = (uint32_t)(u + 10u);
    int64_t exact = (int64_t)u + 10LL;
    printf("FACT u32_wrap_4294967295_plus_10_is_9 %d\n", wrapped == 9u);
    printf("FACT i64_exact_4294967295_plus_10 %d\n", exact == 4294967305LL);

    int neg1 = -1;
    uint32_t umax = 4294967295u;
    int cmp_i32_u32 = ((uint32_t)neg1 == umax);
    int cmp_i64_u32 = ((int64_t)neg1 == (int64_t)umax);
    printf("FACT c99_i32_neg1_eq_u32_max %d\n", cmp_i32_u32 == 1);
    printf("FACT c99_i64_neg1_ne_u32_max %d\n", cmp_i64_u32 == 0);

    /* Deterministic sweep of uint32_t + k wrap vs int64_t exact */
    static const uint32_t xs[16] = {
      0u, 1u, 100u, 2147483647u, 2147483648u, 4294967285u, 4294967286u, 4294967287u,
      4294967288u, 4294967289u, 4294967290u, 4294967291u, 4294967292u, 4294967293u,
      4294967294u, 4294967295u
    };
    static const uint32_t ks[8] = {0u, 1u, 2u, 5u, 10u, 16u, 100u, 1000u};
    for (int i = 0; i < 16; ++i) {
      for (int j = 0; j < 8; ++j) {
        uint32_t w = (uint32_t)(xs[i] + ks[j]);
        int64_t ex = (int64_t)xs[i] + (int64_t)ks[j];
        printf("ARITH %u %u %u %lld %d %d\n",
               xs[i], ks[j], w, (long long)ex, w < 100u ? 1 : 0, ex < 100LL ? 1 : 0);
      }
    }
  }

  /* 4. Bittree bounds, separation, and object_pointer facts */
  {
    printf("FACT bt_init_oob_4_vs_256_false %d\n", bt_init_bounds_ok(4096, 4, 4096, 256) == 0);
    printf("FACT bt_init_inbounds_4_vs_4_true %d\n", bt_init_bounds_ok(4096, 4, 4096, 4) == 1);
    printf("FACT bt_init_empty_range_true %d\n", bt_init_bounds_ok(4096, 4, 9999, 0) == 1);
    printf("FACT bt_sep_adjacent_true %d\n", bt_separated(0, 4, 4, 4) == 1);
    printf("FACT bt_sep_overlap_false %d\n", bt_separated(0, 5, 4, 4) == 0);

    static const int64_t addrs[8] = {4095, 4096, 4097, 4098, 4099, 4100, 4104, 8192};
    static const int64_t qszs[8] = {-1, 0, 1, 2, 4, 5, 16, 256};
    for (int i = 0; i < 8; ++i) {
      for (int j = 0; j < 8; ++j) {
        int ok = bt_init_bounds_ok(4096, 4, addrs[i], qszs[j]);
        int sep = bt_separated(4096, 4, addrs[i], qszs[j]);
        printf("BTREE %lld %lld %d %d\n",
               (long long)addrs[i], (long long)qszs[j], ok, sep);
      }
    }
  }

  /* 5. Temporal timestamp monotonicity & reuse detection */
  {
    uint32_t clk = 2;
    uint32_t ts1 = ++clk;
    uint32_t ts2 = ++clk;
    printf("FACT temporal_reuse_distinct %d\n", (ts1 != ts2) && (ts1 > 0) && (ts2 > ts1));
    for (uint32_t c = 0; c < 64; ++c) {
      uint32_t a = c + 1;
      uint32_t b = c + 2;
      uint32_t expected_b = c + 2u;
      printf("TEMP %u %u %u %d %d\n", c, a, b, a == b ? 1 : 0, b == expected_b ? 1 : 0);
    }
  }

  /* 6. Libc C99 ground truth: strncat non-NUL src, memcmp overlap, snprintf %04d */
  {
    char dest[10] = "hi";
    char src[3] = {'a', 'b', 'c'};
    volatile size_t n3 = 3;
    strncat(dest, src, n3);
    printf("FACT c99_strncat_non_nul_ok %d\n",
           strcmp(dest, "hiabc") == 0 && strncat_src_ok_c99(src, 3, 3) == 1);

    char a[4] = "abcd";
    int mc = memcmp(a, a, 4);
    printf("FACT c99_memcmp_self_zero %d\n", mc == 0);

    char fmtbuf[32];
    int wn = snprintf(fmtbuf, sizeof(fmtbuf), "%s %04d", "hi", 42);
    printf("FACT c99_snprintf_zero_pad %d\n", wn == 7 && strcmp(fmtbuf, "hi 0042") == 0);

    for (int n = 0; n <= 5; ++n) {
      int ok_nonnul = strncat_src_ok_c99(src, 3, n);
      char srcz[4] = {'a', 'b', 'c', '\0'};
      int ok_nul = strncat_src_ok_c99(srcz, 4, n);
      printf("LIBC %d %d %d\n", n, ok_nonnul, ok_nul);
    }
  }

  /* 7. Inductive division non-injectivity fact (C99 truncating division) */
  {
    int q2 = 2 / 2;
    int q3 = 3 / 2;
    printf("FACT c99_div_non_injective %d\n", q2 == 1 && q3 == 1 && (3 % 2 == 1));
  }

  return 0;
}
