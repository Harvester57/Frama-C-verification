/* C99 ground-truth oracle for WpQed_core differential validation (Part A).
 *
 * Strictly UB-free ISO C99, compiled four ways (gcc/clang x -O0/-O2 with
 * -std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror -lm)
 * plus ASan/UBSan. Emits:
 *   - FACT <name> <0|1>    : concrete ground-truth facts refuting upstream bugs
 *   - ARITH <op> ...       : parameterized C99 integer arithmetic/cast records
 *   - BITWISE <op> ...     : parameterized C99 bitwise/shift records
 *   - F32 <op> <hex...>    : parameterized IEEE-754 binary32 records
 *   - F64 <op> <hex...>    : parameterized IEEE-754 binary64 records
 *
 * All records are cross-checked against extracted Wp_qed_core_rocq in Part E.
 */

#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t f32_to_bits(float x) {
    uint32_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static float bits_to_f32(uint32_t u) {
    float x = 0.0f;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static uint64_t f64_to_bits(double x) {
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

/* Volatile barriers prevent compile-time constant folding across FE_* changes
 * and preserve exact IEEE-754 runtime behavior at both -O0 and -O2. */
static float v_f32(float x) {
    volatile float vx = x;
    return vx;
}

static double v_f64(double x) {
    volatile double vx = x;
    return vx;
}

static uint64_t v_u64(uint64_t x) {
    volatile uint64_t vx = x;
    return vx;
}

static int32_t v_i32(int32_t x) {
    volatile int32_t vx = x;
    return vx;
}

static float f64_to_f32_bar(double d) {
    volatile double vd = d;
    volatile float vf = (float)vd;
    return vf;
}

/* Canonicalize any NaN payload to quiet NaN 0x7fc00000 / 0x7ff8000000000000 so
 * gcc/clang x86_64/arm64 agree byte-for-byte on NaN outputs. */
static uint32_t canon_f32_bits(float x) {
    if (isnan(x)) {
        return 0x7fc00000u;
    }
    return f32_to_bits(x);
}

static uint64_t canon_f64_bits(double x) {
    if (isnan(x)) {
        return 0x7ff8000000000000ULL;
    }
    return f64_to_bits(x);
}

static void emit_fact(const char *name, int ok) {
    printf("FACT %s %d\n", name, ok ? 1 : 0);
}

struct Inner {
    int a;
    char b;
};

struct O1 {
    struct Inner in1;
    char c;
};

struct O2 {
    int a;
    char b;
    char c;
};

static void run_core_facts(void) {
    /* 1. Integer arithmetic facts */
    {
        volatile int two = 2;
        volatile int neg5 = -5;
        volatile int zero = 0;
        _Bool b2 = (_Bool)two;
        _Bool bn5 = (_Bool)neg5;
        _Bool b0 = (_Bool)zero;
        emit_fact("cbool_cast_2_is_1", b2 == 1 && bn5 == 1 && b0 == 0);

        volatile uint32_t umax = 0xFFFFFFFFu;
        volatile int32_t s_from_u = (int32_t)umax;
        volatile uint8_t u8_from_neg1 = (uint8_t)v_i32(-1);
        volatile int8_t s8_from_255 = (int8_t)(uint8_t)255;
        emit_fact("cint_signed_unsigned_casts",
                  s_from_u == -1 && u8_from_neg1 == 255u && s8_from_255 == -1);

        volatile int32_t n7 = -7;
        volatile int32_t p2 = 2;
        volatile int32_t p7 = 7;
        volatile int32_t n2 = -2;
        emit_fact("cdiv_cmod_trunc_negatives",
                  (n7 / p2) == -3 && (n7 % p2) == -1 &&
                  (p7 / n2) == -3 && (p7 % n2) == 1 &&
                  (n7 / n2) == 3 && (n7 % n2) == -1);

        emit_fact("cint_abs_basic",
                  abs(v_i32(-42)) == 42 && abs(v_i32(0)) == 0 && abs(v_i32(42)) == 42);
    }

    /* 2. Bitwise & shift facts (UB-free two's-complement) */
    {
        volatile uint32_t u_neg1 = 0xFFFFFFFFu;
        int32_t sh1 = (int32_t)(u_neg1 << 1);
        int32_t sh2 = (int32_t)(u_neg1 << 2);
        emit_fact("bw_neg1_lsl_monotone_reverses",
                  sh1 == -2 && sh2 == -4 && (sh1 > sh2));

        volatile uint32_t a = 0xFFFFFFFFu;
        volatile uint32_t b = 5u;
        int32_t land_neg1_5 = (int32_t)(a & b);
        emit_fact("bw_land_neg1_5_gt_0", land_neg1_5 == 5 && land_neg1_5 > 0);

        volatile uint64_t x64 = 0x0123456789ABCDEFULL;
        volatile uint64_t y64 = 0xFEDCBA9876543210ULL;
        emit_fact("bw_64bit_ops",
                  (x64 & y64) == 0ULL &&
                  (x64 | y64) == 0xFFFFFFFFFFFFFFFFULL &&
                  (x64 ^ y64) == 0xFFFFFFFFFFFFFFFFULL &&
                  (~x64) == y64 &&
                  ((5ULL >> 1) == 2ULL) &&
                  ((1ULL << 40) == 1099511627776ULL));
    }

    /* 3. IEEE-754 float facts */
    {
        float pz = v_f32(0.0f);
        float nz = v_f32(-0.0f);
        float one = v_f32(1.0f);
        float mone = v_f32(-1.0f);

        emit_fact("flt_neg_zero_signbit",
                  signbit(pz) == 0 && signbit(nz) != 0 &&
                  f32_to_bits(pz) == 0x00000000u &&
                  f32_to_bits(nz) == 0x80000000u &&
                  (nz == pz));

        float div_nz = one / nz;
        emit_fact("flt_one_div_neg_zero_is_neg_inf",
                  isinf(div_nz) && signbit(div_nz) != 0 &&
                  f32_to_bits(div_nz) == 0xff800000u);

        float prod = mone * pz;
        float div_prod = one / prod;
        emit_fact("flt_neg_one_mul_zero_div_is_neg_inf",
                  signbit(prod) != 0 && f32_to_bits(prod) == 0x80000000u &&
                  isinf(div_prod) && signbit(div_prod) != 0 &&
                  f32_to_bits(div_prod) == 0xff800000u);

        /* Gap witness in (FLT_MAX, FLT_MAX + 1/2 ulp): rounds to finite FLT_MAX under RNE */
        double gap_d = v_f64(340282351709316549048844615780085366784.0);
        float gap_f = (float)gap_d;
        emit_fact("flt_rne_gap_is_finite_flt_max",
                  isfinite(gap_f) && f32_to_bits(gap_f) == 0x7f7fffffu && gap_f == FLT_MAX);

        /* Directed rounding: RTZ on 2^128 clamps to finite FLT_MAX */
        double p128 = v_f64(ldexp(1.0, 128));
        double np128 = v_f64(-ldexp(1.0, 128));
        fesetround(FE_TOWARDZERO);
        float rtz_f = f64_to_f32_bar(p128);
        fesetround(FE_DOWNWARD);
        float rtn_f = f64_to_f32_bar(p128);
        fesetround(FE_UPWARD);
        float rtp_neg_f = f64_to_f32_bar(np128);
        fesetround(FE_TONEAREST);
        emit_fact("flt_rtz_2p128_is_finite_flt_max",
                  isfinite(rtz_f) && f32_to_bits(rtz_f) == 0x7f7fffffu &&
                  isfinite(rtn_f) && f32_to_bits(rtn_f) == 0x7f7fffffu &&
                  isfinite(rtp_neg_f) && f32_to_bits(rtp_neg_f) == 0xff7fffffu);

        /* C99 6.3.1.2 float-to-bool: -0.0f is false, NaN is true */
        float qnan = v_f32(bits_to_f32(0x7fc00000u));
        int cond_nz = nz ? 1 : 0;
        int cond_pz = pz ? 1 : 0;
        int cond_nan = qnan ? 1 : 0;
        int cond_inf = (one / pz) ? 1 : 0;
        emit_fact("flt_bool_neg_zero_false_nan_true",
                  cond_nz == 0 && cond_pz == 0 && cond_nan == 1 && cond_inf == 1);

        /* Single vs double rounding on 2^54 + 2^30 + 1 */
        uint64_t dr_w = v_u64((1ULL << 54) + (1ULL << 30) + 1ULL);
        float single_r = (float)dr_w;
        float double_r = (float)(double)dr_w;
        emit_fact("flt_single_vs_double_rounding",
                  f32_to_bits(single_r) == 1518338049u &&
                  f32_to_bits(double_r) == 1518338048u &&
                  f32_to_bits(single_r) != f32_to_bits(double_r));
    }

    /* 4. Memory layout facts */
    {
        volatile int a[2][3] = {{0, 1, 2}, {3, 4, 5}};
        emit_fact("mem_2d_row_major",
                  a[0][1] == 1 && a[1][0] == 3 && a[0][1] != a[1][0]);

        struct O1 o1;
        memset(&o1, 0, sizeof(o1));
        o1.in1.a = 10;
        o1.in1.b = 2;
        o1.c = 7;
        size_t off_o1_c = offsetof(struct O1, c);
        size_t off_o2_c = offsetof(struct O2, c);
        /* Write at O2.c offset (inside Inner tail padding) via unsigned char* (UB-free) */
        unsigned char *raw = (unsigned char *)&o1;
        raw[off_o2_c] = 4;
        emit_fact("mem_struct_tail_padding_disjoint",
                  off_o1_c == 8 && off_o2_c == 5 && off_o1_c != off_o2_c && o1.c == 7);

        /* Signed/unsigned int aliasing is explicitly permitted by C99 6.5p7 */
        int x = 1;
        unsigned int *up = (unsigned int *)&x;
        *up = 2u;
        emit_fact("mem_unsigned_signed_alias_updates_x", x == 2);

        const char *s = "\xff";
        int sc = (int)(signed char)s[0];
        int uc = (int)(unsigned char)s[0];
        emit_fact("mem_cstring_signed_char_ff_is_neg1", sc == -1 && uc == 255);
    }
}

static void run_parameterized_arith(void) {
    const int64_t vals[] = {
        -100000, -32769, -32768, -129, -128, -7, -2, -1,
        0, 1, 2, 7, 127, 128, 255, 256, 32767, 32768, 65535, 65536, 100000
    };
    size_t n = sizeof(vals) / sizeof(vals[0]);

    for (size_t i = 0; i < n; i++) {
        int64_t x = vals[i];
        int b = ((_Bool)x) ? 1 : 0;
        uint8_t u8 = (uint8_t)x;
        int8_t s8 = (int8_t)(uint8_t)x;
        uint16_t u16 = (uint16_t)x;
        int16_t s16 = (int16_t)(uint16_t)x;
        uint32_t u32 = (uint32_t)x;
        int32_t s32 = (int32_t)(uint32_t)x;
        printf("ARITH CAST %" PRId64 " %d %" PRIu8 " %" PRId8 " %" PRIu16 " %" PRId16 " %" PRIu32 " %" PRId32 "\n",
               x, b, u8, s8, u16, s16, u32, s32);
    }

    const int32_t num[] = {-100, -17, -7, -2, -1, 0, 1, 2, 7, 17, 100};
    const int32_t den[] = {-7, -3, -2, -1, 1, 2, 3, 7};
    for (size_t i = 0; i < sizeof(num) / sizeof(num[0]); i++) {
        for (size_t j = 0; j < sizeof(den) / sizeof(den[0]); j++) {
            int32_t a = v_i32(num[i]);
            int32_t d = v_i32(den[j]);
            int32_t q = a / d;
            int32_t r = a % d;
            printf("ARITH DIVMOD %" PRId32 " %" PRId32 " %" PRId32 " %" PRId32 "\n", a, d, q, r);
        }
    }
}

static void run_parameterized_bitwise(void) {
    const uint32_t xs[] = {
        0u, 1u, 2u, 5u, 7u, 15u, 42u, 127u, 128u, 255u,
        0x12345678u, 0x80000000u, 0xA5A5A5A5u, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    const uint32_t ys[] = {
        0u, 1u, 5u, 0x00FF00FFu, 0x5A5A5A5Au, 0x80000000u, 0xFFFFFFFFu
    };
    for (size_t i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
        uint32_t x = xs[i];
        printf("BITWISE NOT32 %" PRIu32 " %" PRIu32 "\n", x, ~x);
        for (size_t j = 0; j < sizeof(ys) / sizeof(ys[0]); j++) {
            uint32_t y = ys[j];
            printf("BITWISE BIN32 %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",
                   x, y, x & y, x | y, x ^ y);
        }
    }
    const uint32_t shifts[] = {0u, 1u, 2u, 7u, 16u, 31u};
    for (size_t i = 0; i < 8; i++) {
        uint32_t x = xs[i * 2];
        for (size_t s = 0; s < sizeof(shifts) / sizeof(shifts[0]); s++) {
            uint32_t sh = shifts[s];
            printf("BITWISE SH32 %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",
                   x, sh, x << sh, x >> sh);
        }
    }
}

static void run_parameterized_floats(void) {
    const uint32_t f32_bits[] = {
        0x00000000u, /* +0.0 */
        0x80000000u, /* -0.0 */
        0x00000001u, /* min subnormal */
        0x80000001u, /* -min subnormal */
        0x3f800000u, /* +1.0 */
        0xbf800000u, /* -1.0 */
        0x40000000u, /* +2.0 */
        0x3fc00000u, /* +1.5 */
        0xbf000000u, /* -0.5 */
        0x7f7fffffu, /* +FLT_MAX */
        0xff7fffffu, /* -FLT_MAX */
        0x7f800000u, /* +inf */
        0xff800000u, /* -inf */
        0x7fc00000u  /* qNaN */
    };
    size_t n = sizeof(f32_bits) / sizeof(f32_bits[0]);

    for (size_t i = 0; i < n; i++) {
        float a = v_f32(bits_to_f32(f32_bits[i]));
        float neg_a = -a;
        int is_fin = isfinite(a) ? 1 : 0;
        int is_n = isnan(a) ? 1 : 0;
        int is_i = isinf(a) ? 1 : 0;
        int tb = a ? 1 : 0;
        double d = (double)a;
        printf("F32 UN %08" PRIx32 " %08" PRIx32 " %d %d %d %d %016" PRIx64 "\n",
               f32_bits[i], canon_f32_bits(neg_a), is_fin, is_n, is_i, tb, canon_f64_bits(d));
    }

    for (size_t i = 0; i < n; i++) {
        float a = v_f32(bits_to_f32(f32_bits[i]));
        for (size_t j = 0; j < n; j++) {
            float b = v_f32(bits_to_f32(f32_bits[j]));
            float add = a + b;
            float sub = a - b;
            float mul = a * b;
            float dv = a / b;
            int feq = (a == b) ? 1 : 0;
            printf("F32 BIN %08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %d\n",
                   f32_bits[i], f32_bits[j],
                   canon_f32_bits(add), canon_f32_bits(sub),
                   canon_f32_bits(mul), canon_f32_bits(dv), feq);
        }
    }

    /* Key f64 -> f32 conversions including gap witness and subnormals */
    const double f64_vals[] = {
        0.0, -0.0, 1.0, -1.0, 1.5, -0.5,
        340282351709316549048844615780085366784.0, /* gap -> FLT_MAX */
        340282356779733661637539395458142568448.0, /* threshold -> +inf */
        -340282351709316549048844615780085366784.0,
        -340282356779733661637539395458142568448.0,
        1e300, -1e300, 1e-45, -1e-45
    };
    for (size_t i = 0; i < sizeof(f64_vals) / sizeof(f64_vals[0]); i++) {
        double d = v_f64(f64_vals[i]);
        float f = (float)d;
        printf("F64 TO_F32 %016" PRIx64 " %08" PRIx32 "\n",
               canon_f64_bits(d), canon_f32_bits(f));
    }
}

int main(void) {
    run_core_facts();
    run_parameterized_arith();
    run_parameterized_bitwise();
    run_parameterized_floats();
    return 0;
}
