/* Real C99 concrete ground-truth oracle for Cvalue_core verification.
   Compiled 4 ways with gcc and clang under -std=c99 -Wall -Wextra -Werror
   (-O2 and -O0) inside framac-analysis:latest, verified 4-way bit-exact via cmp.
   Strictly conforming, zero-UB C99 covering:
     1. IEEE-754 memcpy bit-level reinterpretation (float <-> u32/i32,
        double <-> u64/i64), including +-0.0, +-inf, quiet NaNs, subnormal
        boundaries, sign-bit transitions, and deterministic pseudo-random bits.
     2. Float <-> Int scalar casts (f32/f64 <-> i8/u8/i16/u16/i32/u32/i64/u64)
        within strictly representable ranges, explicitly exercising +-2^24 and
        +-2^53 rounding boundaries, tie-to-even boundaries, and truncation
        toward zero on (-1.0, +1.0) including -0.0.
     3. Pointer arithmetic (p + k, p - k), same-base pointer subtraction
        (p1 - p2) for element strides factor in {1, 2, 4, 8}, and pointer
        comparisons (<, <=, >, >=, ==, != on same-base including one-past-the-end;
        ==, != on NULL and distinct-base in-bounds objects).
     4. Scalar integer casts, arithmetic (unsigned wrapping, non-overflowing
        signed ops), shifts (0 <= s < width, non-overflowing signed shl),
        bitwise ops (and/or/xor/not), and integer comparisons. */

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Deterministic xorshift64* PRNG */
static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t next_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

static size_t next_range(size_t bound) {
    return (size_t)(next_u64() % (uint64_t)bound);
}

/* =========================================================================
 * IEEE-754 bit helpers (no <math.h> / -lm required)
 * ========================================================================= */

static float bits_to_f32(uint32_t b) {
    float x = 0.0f;
    memcpy(&x, &b, sizeof(x));
    return x;
}

static uint32_t f32_to_bits(float x) {
    uint32_t b = 0u;
    memcpy(&b, &x, sizeof(b));
    return b;
}

static double bits_to_f64(uint64_t b) {
    double x = 0.0;
    memcpy(&x, &b, sizeof(x));
    return x;
}

static uint64_t f64_to_bits(double x) {
    uint64_t b = 0u;
    memcpy(&b, &x, sizeof(b));
    return b;
}

static bool f32_bits_is_finite(uint32_t b) {
    return (b & UINT32_C(0x7f800000)) != UINT32_C(0x7f800000);
}

static bool f64_bits_is_finite(uint64_t b) {
    return (b & UINT64_C(0x7ff0000000000000)) != UINT64_C(0x7ff0000000000000);
}

static const char *f32_bits_class(uint32_t b) {
    uint32_t exp  = (b >> 23) & UINT32_C(0xff);
    uint32_t mant = b & UINT32_C(0x007fffff);
    if (exp == UINT32_C(0xff)) {
        return (mant == 0u) ? "inf" : "nan";
    }
    if (exp == 0u) {
        return (mant == 0u) ? "zero" : "subnormal";
    }
    return "normal";
}

static const char *f64_bits_class(uint64_t b) {
    uint64_t exp  = (b >> 52) & UINT64_C(0x7ff);
    uint64_t mant = b & UINT64_C(0x000fffffffffffff);
    if (exp == UINT64_C(0x7ff)) {
        return (mant == 0u) ? "inf" : "nan";
    }
    if (exp == 0u) {
        return (mant == 0u) ? "zero" : "subnormal";
    }
    return "normal";
}

/* Ensure any NaN bit pattern is a quiet NaN (never sNaN). */
static uint32_t sanitize_f32_qnan(uint32_t b) {
    if (((b & UINT32_C(0x7f800000)) == UINT32_C(0x7f800000)) &&
        ((b & UINT32_C(0x007fffff)) != 0u)) {
        b |= UINT32_C(0x00400000);
    }
    return b;
}

static uint64_t sanitize_f64_qnan(uint64_t b) {
    if (((b & UINT64_C(0x7ff0000000000000)) == UINT64_C(0x7ff0000000000000)) &&
        ((b & UINT64_C(0x000fffffffffffff)) != 0u)) {
        b |= UINT64_C(0x0008000000000000);
    }
    return b;
}

/* =========================================================================
 * Category 1: IEEE-754 memcpy bit-level reinterpretation
 *   REINT_F32 <u32_hex> <u32_dec> <i32_dec> <fclass> <signbit> <rt_u32_hex> <rt_i32_dec>
 *   REINT_F64 <u64_hex> <u64_dec> <i64_dec> <fclass> <signbit> <rt_u64_hex> <rt_i64_dec>
 * ========================================================================= */

static void emit_reint_f32(uint32_t bits) {
    bits = sanitize_f32_qnan(bits);

    /* Forward: uint32_t -> memcpy -> float -> volatile -> memcpy -> uint32_t & int32_t */
    volatile uint32_t vu = bits;
    uint32_t u_in = vu;
    float f = 0.0f;
    memcpy(&f, &u_in, sizeof(f));
    volatile float vf = f;
    float f_rt = vf;

    uint32_t u_mid = 0u;
    int32_t  i_mid = 0;
    memcpy(&u_mid, &f_rt, sizeof(u_mid));
    memcpy(&i_mid, &f_rt, sizeof(i_mid));

    /* Reverse: int32_t -> memcpy -> float -> volatile -> memcpy -> uint32_t & int32_t */
    volatile int32_t vi = i_mid;
    int32_t i_in = vi;
    float f2 = 0.0f;
    memcpy(&f2, &i_in, sizeof(f2));
    volatile float vf2 = f2;
    float f2_rt = vf2;

    uint32_t u_out = 0u;
    int32_t  i_out = 0;
    memcpy(&u_out, &f2_rt, sizeof(u_out));
    memcpy(&i_out, &f2_rt, sizeof(i_out));

    unsigned sign = (unsigned)((u_mid >> 31) & UINT32_C(1));
    printf("REINT_F32 0x%08" PRIx32 " %" PRIu32 " %" PRId32 " %s %u 0x%08" PRIx32 " %" PRId32 "\n",
           u_in, u_in, i_mid, f32_bits_class(u_mid), sign, u_out, i_out);
}

static void emit_reint_f64(uint64_t bits) {
    bits = sanitize_f64_qnan(bits);

    /* Forward: uint64_t -> memcpy -> double -> volatile -> memcpy -> uint64_t & int64_t */
    volatile uint64_t vu = bits;
    uint64_t u_in = vu;
    double d = 0.0;
    memcpy(&d, &u_in, sizeof(d));
    volatile double vd = d;
    double d_rt = vd;

    uint64_t u_mid = 0u;
    int64_t  i_mid = 0;
    memcpy(&u_mid, &d_rt, sizeof(u_mid));
    memcpy(&i_mid, &d_rt, sizeof(i_mid));

    /* Reverse: int64_t -> memcpy -> double -> volatile -> memcpy -> uint64_t & int64_t */
    volatile int64_t vi = i_mid;
    int64_t i_in = vi;
    double d2 = 0.0;
    memcpy(&d2, &i_in, sizeof(d2));
    volatile double vd2 = d2;
    double d2_rt = vd2;

    uint64_t u_out = 0u;
    int64_t  i_out = 0;
    memcpy(&u_out, &d2_rt, sizeof(u_out));
    memcpy(&i_out, &d2_rt, sizeof(i_out));

    unsigned sign = (unsigned)((u_mid >> 63) & UINT64_C(1));
    printf("REINT_F64 0x%016" PRIx64 " %" PRIu64 " %" PRId64 " %s %u 0x%016" PRIx64 " %" PRId64 "\n",
           u_in, u_in, i_mid, f64_bits_class(u_mid), sign, u_out, i_out);
}

static void sweep_reinterpret(void) {
    const uint32_t f32_edges[] = {
        UINT32_C(0x00000000), /* +0.0 */
        UINT32_C(0x80000000), /* -0.0 */
        UINT32_C(0x00000001), /* +min_sub */
        UINT32_C(0x00000002),
        UINT32_C(0x00400000), /* +mid_sub */
        UINT32_C(0x007ffffe),
        UINT32_C(0x007fffff), /* +max_sub */
        UINT32_C(0x00800000), /* +min_norm */
        UINT32_C(0x00800001),
        UINT32_C(0x80000001), /* -min_sub */
        UINT32_C(0x80000002),
        UINT32_C(0x80400000), /* -mid_sub */
        UINT32_C(0x807ffffe),
        UINT32_C(0x807fffff), /* -max_sub */
        UINT32_C(0x80800000), /* -min_norm */
        UINT32_C(0x80800001),
        UINT32_C(0x3f000000), /* +0.5 */
        UINT32_C(0xbf000000), /* -0.5 */
        UINT32_C(0x3f7fffff), /* 1.0 - 2^-24 */
        UINT32_C(0x3f800000), /* +1.0 */
        UINT32_C(0x3f800001), /* 1.0 + 2^-23 */
        UINT32_C(0xbf7fffff), /* -(1.0 - 2^-24) */
        UINT32_C(0xbf800000), /* -1.0 */
        UINT32_C(0xbf800001), /* -(1.0 + 2^-23) */
        UINT32_C(0x4b800000), /* +2^24 */
        UINT32_C(0xcb800000), /* -2^24 */
        UINT32_C(0x7f7ffffe),
        UINT32_C(0x7f7fffff), /* +FLT_MAX */
        UINT32_C(0xff7ffffe),
        UINT32_C(0xff7fffff), /* -FLT_MAX */
        UINT32_C(0x7f800000), /* +inf */
        UINT32_C(0xff800000), /* -inf */
        UINT32_C(0x7fc00000), /* +qNaN canonical */
        UINT32_C(0x7fc00001), /* +qNaN payload 1 */
        UINT32_C(0x7fd55555), /* +qNaN payload */
        UINT32_C(0x7fffffff), /* +qNaN max / INT32_MAX transition */
        UINT32_C(0xffc00000), /* -qNaN canonical */
        UINT32_C(0xffc00001), /* -qNaN payload 1 */
        UINT32_C(0xffffffff)  /* -qNaN all-ones / -1 */
    };
    const size_t n32 = sizeof(f32_edges) / sizeof(f32_edges[0]);
    for (size_t i = 0; i < n32; i++) {
        emit_reint_f32(f32_edges[i]);
    }
    for (size_t i = n32; i < 1000u; i++) {
        uint32_t r = (uint32_t)(next_u64() & UINT64_C(0xffffffff));
        /* Periodically bias toward subnormal, near-zero, near-max, and qNaN */
        if (i % 10u == 0u) {
            r = (r & UINT32_C(0x807fffff)); /* subnormal or +-0.0 */
        } else if (i % 10u == 1u) {
            r = (r & UINT32_C(0x807fffff)) | UINT32_C(0x7f000000); /* near FLT_MAX */
        } else if (i % 10u == 2u) {
            r = (r & UINT32_C(0x803fffff)) | UINT32_C(0x7fc00000); /* qNaN */
        }
        emit_reint_f32(r);
    }

    const uint64_t f64_edges[] = {
        UINT64_C(0x0000000000000000), /* +0.0 */
        UINT64_C(0x8000000000000000), /* -0.0 */
        UINT64_C(0x0000000000000001), /* +min_sub */
        UINT64_C(0x0000000000000002),
        UINT64_C(0x0008000000000000), /* +mid_sub */
        UINT64_C(0x000ffffffffffffe),
        UINT64_C(0x000fffffffffffff), /* +max_sub */
        UINT64_C(0x0010000000000000), /* +min_norm */
        UINT64_C(0x0010000000000001),
        UINT64_C(0x8000000000000001), /* -min_sub */
        UINT64_C(0x8000000000000002),
        UINT64_C(0x8008000000000000), /* -mid_sub */
        UINT64_C(0x800ffffffffffffe),
        UINT64_C(0x800fffffffffffff), /* -max_sub */
        UINT64_C(0x8010000000000000), /* -min_norm */
        UINT64_C(0x8010000000000001),
        UINT64_C(0x3fe0000000000000), /* +0.5 */
        UINT64_C(0xbfe0000000000000), /* -0.5 */
        UINT64_C(0x3fefffffffffffff), /* 1.0 - 2^-53 */
        UINT64_C(0x3ff0000000000000), /* +1.0 */
        UINT64_C(0x3ff0000000000001), /* 1.0 + 2^-52 */
        UINT64_C(0xbfefffffffffffff), /* -(1.0 - 2^-53) */
        UINT64_C(0xbff0000000000000), /* -1.0 */
        UINT64_C(0xbff0000000000001), /* -(1.0 + 2^-52) */
        UINT64_C(0x4340000000000000), /* +2^53 */
        UINT64_C(0xc340000000000000), /* -2^53 */
        UINT64_C(0x7feffffffffffffe),
        UINT64_C(0x7fefffffffffffff), /* +DBL_MAX */
        UINT64_C(0xffeffffffffffffe),
        UINT64_C(0xffefffffffffffff), /* -DBL_MAX */
        UINT64_C(0x7ff0000000000000), /* +inf */
        UINT64_C(0xfff0000000000000), /* -inf */
        UINT64_C(0x7ff8000000000000), /* +qNaN canonical */
        UINT64_C(0x7ff8000000000001), /* +qNaN payload 1 */
        UINT64_C(0x7ffaaaaaaaaaaaaa), /* +qNaN payload */
        UINT64_C(0x7fffffffffffffff), /* +qNaN max / INT64_MAX transition */
        UINT64_C(0xfff8000000000000), /* -qNaN canonical */
        UINT64_C(0xfff8000000000001), /* -qNaN payload 1 */
        UINT64_C(0xffffffffffffffff)  /* -qNaN all-ones / -1 */
    };
    const size_t n64 = sizeof(f64_edges) / sizeof(f64_edges[0]);
    for (size_t i = 0; i < n64; i++) {
        emit_reint_f64(f64_edges[i]);
    }
    for (size_t i = n64; i < 1000u; i++) {
        uint64_t r = next_u64();
        if (i % 10u == 0u) {
            r = (r & UINT64_C(0x800fffffffffffff)); /* subnormal or +-0.0 */
        } else if (i % 10u == 1u) {
            r = (r & UINT64_C(0x800fffffffffffff)) | UINT64_C(0x7fe0000000000000); /* near DBL_MAX */
        } else if (i % 10u == 2u) {
            r = (r & UINT64_C(0x8007ffffffffffff)) | UINT64_C(0x7ff8000000000000); /* qNaN */
        }
        emit_reint_f64(r);
    }
}

/* =========================================================================
 * Category 2: Float <-> Int scalar casts (strictly zero-UB C99)
 *   F2I <fty> <ity> <f_hex> <int_val>
 *   I2F <ity> <fty> <int_val> <f_hex>
 * ========================================================================= */

static void emit_f2i_f32(float x) {
    uint32_t xb = f32_to_bits(x);
    if (!f32_bits_is_finite(xb)) return;
    double dx = (double)x;
    volatile float vx = x;

    if (dx > -129.0 && dx < 128.0) {
        volatile int8_t r = (int8_t)vx;
        printf("F2I f32 i8 0x%08" PRIx32 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (dx > -1.0 && dx < 256.0) {
        volatile uint8_t r = (uint8_t)vx;
        printf("F2I f32 u8 0x%08" PRIx32 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (dx > -32769.0 && dx < 32768.0) {
        volatile int16_t r = (int16_t)vx;
        printf("F2I f32 i16 0x%08" PRIx32 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (dx > -1.0 && dx < 65536.0) {
        volatile uint16_t r = (uint16_t)vx;
        printf("F2I f32 u16 0x%08" PRIx32 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (dx > -2147483649.0 && dx < 2147483648.0) {
        volatile int32_t r = (int32_t)vx;
        printf("F2I f32 i32 0x%08" PRIx32 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (dx > -1.0 && dx < 4294967296.0) {
        volatile uint32_t r = (uint32_t)vx;
        printf("F2I f32 u32 0x%08" PRIx32 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (dx >= -9223372036854775808.0 && dx < 9223372036854775808.0) {
        volatile int64_t r = (int64_t)vx;
        printf("F2I f32 i64 0x%08" PRIx32 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (dx > -1.0 && dx < 18446744073709551616.0) {
        volatile uint64_t r = (uint64_t)vx;
        printf("F2I f32 u64 0x%08" PRIx32 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
}

static void emit_f2i_f64(double x) {
    uint64_t xb = f64_to_bits(x);
    if (!f64_bits_is_finite(xb)) return;
    volatile double vx = x;

    if (x > -129.0 && x < 128.0) {
        volatile int8_t r = (int8_t)vx;
        printf("F2I f64 i8 0x%016" PRIx64 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (x > -1.0 && x < 256.0) {
        volatile uint8_t r = (uint8_t)vx;
        printf("F2I f64 u8 0x%016" PRIx64 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (x > -32769.0 && x < 32768.0) {
        volatile int16_t r = (int16_t)vx;
        printf("F2I f64 i16 0x%016" PRIx64 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (x > -1.0 && x < 65536.0) {
        volatile uint16_t r = (uint16_t)vx;
        printf("F2I f64 u16 0x%016" PRIx64 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (x > -2147483649.0 && x < 2147483648.0) {
        volatile int32_t r = (int32_t)vx;
        printf("F2I f64 i32 0x%016" PRIx64 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (x > -1.0 && x < 4294967296.0) {
        volatile uint32_t r = (uint32_t)vx;
        printf("F2I f64 u32 0x%016" PRIx64 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
    if (x >= -9223372036854775808.0 && x < 9223372036854775808.0) {
        volatile int64_t r = (int64_t)vx;
        printf("F2I f64 i64 0x%016" PRIx64 " %" PRId64 "\n", xb, (int64_t)r);
    }
    if (x > -1.0 && x < 18446744073709551616.0) {
        volatile uint64_t r = (uint64_t)vx;
        printf("F2I f64 u64 0x%016" PRIx64 " %" PRIu64 "\n", xb, (uint64_t)r);
    }
}

static void sweep_float_int_casts(void) {
    /* Curated f32 -> int boundary values (including (-1, +1) truncation, -0.0, subnormals, +-2^24, 2^31, 2^63) */
    const float f32_edges[] = {
        bits_to_f32(UINT32_C(0x80000000)), /* -0.0 */
        bits_to_f32(UINT32_C(0x00000000)), /* +0.0 */
        bits_to_f32(UINT32_C(0x80000001)), /* -min_sub */
        bits_to_f32(UINT32_C(0x00000001)), /* +min_sub */
        bits_to_f32(UINT32_C(0x807fffff)), /* -max_sub */
        bits_to_f32(UINT32_C(0x007fffff)), /* +max_sub */
        bits_to_f32(UINT32_C(0x80800000)), /* -min_norm */
        bits_to_f32(UINT32_C(0x00800000)), /* +min_norm */
        bits_to_f32(UINT32_C(0xbf7fffff)), /* -(1 - 2^-24) */
        bits_to_f32(UINT32_C(0x3f7fffff)), /* +(1 - 2^-24) */
        -0.999f, -0.75f, -0.5f, -0.25f, -0.0001f,
        0.0001f, 0.25f, 0.5f, 0.75f, 0.999f,
        -1.0f, -1.5f, -1.999f, 1.0f, 1.5f, 1.999f,
        -128.999f, -128.5f, -128.0f, -127.5f, 127.0f, 127.5f, 127.999f,
        255.0f, 255.5f, 255.999f,
        -32768.99f, -32768.0f, -32767.5f, 32767.0f, 32767.99f,
        65535.0f, 65535.99f,
        -16777216.0f, -16777215.0f, 16777215.0f, 16777216.0f, 16777218.0f,
        -2147483648.0f, 2147483520.0f, 4294967040.0f,
        -0x1p+63f, 0x1.fffffep+62f, 0x1.fffffep+63f
    };
    for (size_t i = 0; i < sizeof(f32_edges) / sizeof(f32_edges[0]); i++) {
        emit_f2i_f32(f32_edges[i]);
    }
    /* Seeded random finite f32 values across integer-representable exponents */
    for (size_t i = 0; i < 200u; i++) {
        uint64_t r = next_u64();
        uint32_t sign = (r & 1u) ? UINT32_C(0x80000000) : UINT32_C(0);
        uint32_t mant = (uint32_t)((r >> 1) & UINT32_C(0x007fffff));
        /* Exponents from 118 (2^-9) to 190 (2^63) */
        uint32_t exp = 118u + (uint32_t)((r >> 24) % 73u);
        float x = bits_to_f32(sign | (exp << 23) | mant);
        emit_f2i_f32(x);
    }

    /* Curated f64 -> int boundary values */
    const double f64_edges[] = {
        bits_to_f64(UINT64_C(0x8000000000000000)), /* -0.0 */
        bits_to_f64(UINT64_C(0x0000000000000000)), /* +0.0 */
        bits_to_f64(UINT64_C(0x8000000000000001)), /* -min_sub */
        bits_to_f64(UINT64_C(0x0000000000000001)), /* +min_sub */
        bits_to_f64(UINT64_C(0x800fffffffffffff)), /* -max_sub */
        bits_to_f64(UINT64_C(0x000fffffffffffff)), /* +max_sub */
        bits_to_f64(UINT64_C(0x8010000000000000)), /* -min_norm */
        bits_to_f64(UINT64_C(0x0010000000000000)), /* +min_norm */
        bits_to_f64(UINT64_C(0xbfefffffffffffff)), /* -(1 - 2^-53) */
        bits_to_f64(UINT64_C(0x3fefffffffffffff)), /* +(1 - 2^-53) */
        -0.999999999, -0.75, -0.5, -0.25, -1e-9,
        1e-9, 0.25, 0.5, 0.75, 0.999999999,
        -1.0, -1.5, -1.999999, 1.0, 1.5, 1.999999,
        -128.999999, -128.5, -128.0, 127.0, 127.5, 127.999999,
        255.0, 255.5, 255.999999,
        -32768.999999, -32768.0, 32767.0, 32767.999999,
        65535.0, 65535.999999,
        -16777217.0, -16777216.0, -16777215.0, 16777215.0, 16777216.0, 16777217.0,
        -2147483648.999999, -2147483648.0, 2147483647.0, 2147483647.999999,
        4294967295.0, 4294967295.999999,
        -9007199254740992.0, -9007199254740991.0, 9007199254740991.0, 9007199254740992.0,
        -0x1p+63, 0x1.fffffffffffffp+62, 0x1.fffffffffffffp+63
    };
    for (size_t i = 0; i < sizeof(f64_edges) / sizeof(f64_edges[0]); i++) {
        emit_f2i_f64(f64_edges[i]);
    }
    /* Seeded random finite f64 values across integer-representable exponents */
    for (size_t i = 0; i < 200u; i++) {
        uint64_t r = next_u64();
        uint64_t sign = (r & 1u) ? UINT64_C(0x8000000000000000) : UINT64_C(0);
        uint64_t mant = next_u64() & UINT64_C(0x000fffffffffffff);
        /* Exponents from 1014 (2^-9) to 1086 (2^63) */
        uint64_t exp = 1014u + ((r >> 1) % 73u);
        double x = bits_to_f64(sign | (exp << 52) | mant);
        emit_f2i_f64(x);
    }

    /* I2F: int8_t -> f32/f64 */
    const int8_t i8_edges[] = { INT8_MIN, INT8_MIN + 1, -64, -1, 0, 1, 63, INT8_MAX - 1, INT8_MAX };
    for (size_t i = 0; i < sizeof(i8_edges) / sizeof(i8_edges[0]); i++) {
        volatile int8_t vx = i8_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i8 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)i8_edges[i], f32_to_bits(rf));
        printf("I2F i8 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)i8_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 20u; i++) {
        int8_t x = (int8_t)((int)(next_u64() & 0xffu) - 128);
        volatile int8_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i8 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)x, f32_to_bits(rf));
        printf("I2F i8 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)x, f64_to_bits(rd));
    }

    /* I2F: uint8_t -> f32/f64 */
    const uint8_t u8_edges[] = { 0u, 1u, 64u, 127u, 128u, 254u, 255u };
    for (size_t i = 0; i < sizeof(u8_edges) / sizeof(u8_edges[0]); i++) {
        volatile uint8_t vx = u8_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u8 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)u8_edges[i], f32_to_bits(rf));
        printf("I2F u8 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)u8_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 20u; i++) {
        uint8_t x = (uint8_t)(next_u64() & 0xffu);
        volatile uint8_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u8 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)x, f32_to_bits(rf));
        printf("I2F u8 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)x, f64_to_bits(rd));
    }

    /* I2F: int16_t -> f32/f64 */
    const int16_t i16_edges[] = { INT16_MIN, INT16_MIN + 1, -1024, -256, -1, 0, 1, 255, 1024, INT16_MAX - 1, INT16_MAX };
    for (size_t i = 0; i < sizeof(i16_edges) / sizeof(i16_edges[0]); i++) {
        volatile int16_t vx = i16_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i16 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)i16_edges[i], f32_to_bits(rf));
        printf("I2F i16 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)i16_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 25u; i++) {
        uint16_t raw = (uint16_t)(next_u64() & 0xffffu);
        int16_t x = 0;
        memcpy(&x, &raw, sizeof(x));
        volatile int16_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i16 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)x, f32_to_bits(rf));
        printf("I2F i16 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)x, f64_to_bits(rd));
    }

    /* I2F: uint16_t -> f32/f64 */
    const uint16_t u16_edges[] = { 0u, 1u, 255u, 256u, 32767u, 32768u, 65534u, 65535u };
    for (size_t i = 0; i < sizeof(u16_edges) / sizeof(u16_edges[0]); i++) {
        volatile uint16_t vx = u16_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u16 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)u16_edges[i], f32_to_bits(rf));
        printf("I2F u16 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)u16_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 25u; i++) {
        uint16_t x = (uint16_t)(next_u64() & 0xffffu);
        volatile uint16_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u16 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)x, f32_to_bits(rf));
        printf("I2F u16 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)x, f64_to_bits(rd));
    }

    /* I2F: int32_t -> f32/f64 (explicit +-2^24 and tie-to-even boundaries) */
    const int32_t i32_edges[] = {
        INT32_MIN, INT32_MIN + 1, INT32_MIN + 64, INT32_MIN + 65, INT32_MIN + 128,
        -33554438, -33554436, -33554435, -33554434, -33554432,
        -16777220, -16777219, -16777218, -16777217, -16777216, -16777215,
        -1, 0, 1,
        16777215, 16777216, 16777217, 16777218, 16777219, 16777220,
        33554432, 33554434, 33554435, 33554436, 33554438,
        INT32_MAX - 128, INT32_MAX - 64, INT32_MAX - 1, INT32_MAX
    };
    for (size_t i = 0; i < sizeof(i32_edges) / sizeof(i32_edges[0]); i++) {
        volatile int32_t vx = i32_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i32 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)i32_edges[i], f32_to_bits(rf));
        printf("I2F i32 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)i32_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 60u; i++) {
        uint32_t raw = (uint32_t)(next_u64() & UINT64_C(0xffffffff));
        int32_t x = 0;
        memcpy(&x, &raw, sizeof(x));
        volatile int32_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i32 f32 %" PRId64 " 0x%08" PRIx32 "\n", (int64_t)x, f32_to_bits(rf));
        printf("I2F i32 f64 %" PRId64 " 0x%016" PRIx64 "\n", (int64_t)x, f64_to_bits(rd));
    }

    /* I2F: uint32_t -> f32/f64 (explicit 2^24, 2^25 tie-to-even, UINT32_MAX) */
    const uint32_t u32_edges[] = {
        0u, 1u,
        16777215u, 16777216u, 16777217u, 16777218u, 16777219u, 16777220u,
        33554432u, 33554434u, 33554435u, 33554436u, 33554438u,
        2147483647u, 2147483648u, 2147483712u, 2147483713u,
        UINT32_MAX - 128u, UINT32_MAX - 1u, UINT32_MAX
    };
    for (size_t i = 0; i < sizeof(u32_edges) / sizeof(u32_edges[0]); i++) {
        volatile uint32_t vx = u32_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u32 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)u32_edges[i], f32_to_bits(rf));
        printf("I2F u32 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)u32_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 60u; i++) {
        uint32_t x = (uint32_t)(next_u64() & UINT64_C(0xffffffff));
        volatile uint32_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u32 f32 %" PRIu64 " 0x%08" PRIx32 "\n", (uint64_t)x, f32_to_bits(rf));
        printf("I2F u32 f64 %" PRIu64 " 0x%016" PRIx64 "\n", (uint64_t)x, f64_to_bits(rd));
    }

    /* I2F: int64_t -> f32/f64 (explicit +-2^24, +-2^53, +-2^54 tie-to-even, INT64_MIN/MAX) */
    const int64_t i64_edges[] = {
        INT64_MIN, INT64_MIN + 1, INT64_MIN + 512, INT64_MIN + 513, INT64_MIN + 1024,
        INT64_C(-18014398509481990), INT64_C(-18014398509481988),
        INT64_C(-18014398509481986), INT64_C(-18014398509481984),
        INT64_C(-9007199254740996), INT64_C(-9007199254740995),
        INT64_C(-9007199254740994), INT64_C(-9007199254740993),
        INT64_C(-9007199254740992), INT64_C(-9007199254740991),
        INT64_C(-16777219), INT64_C(-16777218), INT64_C(-16777217),
        INT64_C(-16777216), INT64_C(-16777215),
        INT64_C(-1), INT64_C(0), INT64_C(1),
        INT64_C(16777215), INT64_C(16777216), INT64_C(16777217),
        INT64_C(16777218), INT64_C(16777219),
        INT64_C(9007199254740991), INT64_C(9007199254740992),
        INT64_C(9007199254740993), INT64_C(9007199254740994),
        INT64_C(9007199254740995), INT64_C(9007199254740996),
        INT64_C(18014398509481984), INT64_C(18014398509481986),
        INT64_C(18014398509481988), INT64_C(18014398509481990),
        INT64_MAX - 1024, INT64_MAX - 512, INT64_MAX - 1, INT64_MAX
    };
    for (size_t i = 0; i < sizeof(i64_edges) / sizeof(i64_edges[0]); i++) {
        volatile int64_t vx = i64_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i64 f32 %" PRId64 " 0x%08" PRIx32 "\n", i64_edges[i], f32_to_bits(rf));
        printf("I2F i64 f64 %" PRId64 " 0x%016" PRIx64 "\n", i64_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 80u; i++) {
        uint64_t raw = next_u64();
        int64_t x = 0;
        memcpy(&x, &raw, sizeof(x));
        volatile int64_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F i64 f32 %" PRId64 " 0x%08" PRIx32 "\n", x, f32_to_bits(rf));
        printf("I2F i64 f64 %" PRId64 " 0x%016" PRIx64 "\n", x, f64_to_bits(rd));
    }

    /* I2F: uint64_t -> f32/f64 (explicit 2^24, 2^53, 2^54, 2^63, UINT64_MAX) */
    const uint64_t u64_edges[] = {
        UINT64_C(0), UINT64_C(1),
        UINT64_C(16777215), UINT64_C(16777216), UINT64_C(16777217),
        UINT64_C(16777218), UINT64_C(16777219),
        UINT64_C(9007199254740991), UINT64_C(9007199254740992),
        UINT64_C(9007199254740993), UINT64_C(9007199254740994),
        UINT64_C(9007199254740995), UINT64_C(9007199254740996),
        UINT64_C(18014398509481984), UINT64_C(18014398509481986),
        UINT64_C(18014398509481988), UINT64_C(18014398509481990),
        UINT64_C(9223372036854775807), UINT64_C(9223372036854775808),
        UINT64_C(9223372036854776832), UINT64_C(9223372036854776833),
        UINT64_MAX - UINT64_C(2048), UINT64_MAX - UINT64_C(1024),
        UINT64_MAX - UINT64_C(1), UINT64_MAX
    };
    for (size_t i = 0; i < sizeof(u64_edges) / sizeof(u64_edges[0]); i++) {
        volatile uint64_t vx = u64_edges[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u64 f32 %" PRIu64 " 0x%08" PRIx32 "\n", u64_edges[i], f32_to_bits(rf));
        printf("I2F u64 f64 %" PRIu64 " 0x%016" PRIx64 "\n", u64_edges[i], f64_to_bits(rd));
    }
    for (size_t i = 0; i < 80u; i++) {
        uint64_t x = next_u64();
        volatile uint64_t vx = x;
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        printf("I2F u64 f32 %" PRIu64 " 0x%08" PRIx32 "\n", x, f32_to_bits(rf));
        printf("I2F u64 f64 %" PRIu64 " 0x%016" PRIx64 "\n", x, f64_to_bits(rd));
    }
}

/* =========================================================================
 * Category 3: Pointer arithmetic, same-base subtraction, and pointer comparisons
 *   PTR_ADD     <factor> <base_idx> <k> <res_idx> <res_byte_off>
 *   PTR_SUB_OFF <factor> <base_idx> <k> <res_idx> <res_byte_off>
 *   PTR_DIFF    <factor> <idx1> <idx2> <elem_diff> <byte_diff>
 *   PTR_CMP     <kind> <factor> <base1> <off1> <base2> <off2> <op> <res>
 * ========================================================================= */

#define PTR_ARR_LEN 32

#define DEFINE_PTR_SWEEP(NAME, ELEM_T, FACTOR)                                 \
static void NAME(void) {                                                       \
    ELEM_T arr_a[PTR_ARR_LEN];                                                 \
    ELEM_T arr_b[PTR_ARR_LEN];                                                 \
    memset(arr_a, 0, sizeof(arr_a));                                           \
    memset(arr_b, 0, sizeof(arr_b));                                           \
    const size_t key_idx[] = { 0u, 1u, 2u, 7u, 15u, 16u, 31u, PTR_ARR_LEN };   \
    const size_t nkeys = sizeof(key_idx) / sizeof(key_idx[0]);                 \
                                                                               \
    /* 3a. PTR_ADD: p + k strictly within [0, PTR_ARR_LEN] */                  \
    for (size_t bi = 0; bi < nkeys; bi++) {                                    \
        ptrdiff_t base = (ptrdiff_t)key_idx[bi];                               \
        const ptrdiff_t ks[] = { -32, -16, -7, -1, 0, 1, 7, 16, 32 };          \
        for (size_t ki = 0; ki < sizeof(ks) / sizeof(ks[0]); ki++) {           \
            ptrdiff_t k = ks[ki];                                              \
            if (base + k < 0 || base + k > PTR_ARR_LEN) continue;              \
            ELEM_T *volatile vp = arr_a + base;                                \
            volatile ptrdiff_t vk = k;                                         \
            ELEM_T *q = vp + vk;                                               \
            ptrdiff_t res_idx = q - arr_a;                                     \
            ptrdiff_t res_byte = (const char *)q - (const char *)arr_a;        \
            printf("PTR_ADD %u %td %td %td %td\n",                             \
                   (unsigned)(FACTOR), base, k, res_idx, res_byte);            \
        }                                                                      \
    }                                                                          \
    for (size_t t = 0; t < 120u; t++) {                                        \
        ptrdiff_t base = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);              \
        ptrdiff_t target = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);            \
        ptrdiff_t k = target - base;                                           \
        ELEM_T *volatile vp = arr_a + base;                                    \
        volatile ptrdiff_t vk = k;                                             \
        ELEM_T *q = vp + vk;                                                   \
        ptrdiff_t res_idx = q - arr_a;                                         \
        ptrdiff_t res_byte = (const char *)q - (const char *)arr_a;            \
        printf("PTR_ADD %u %td %td %td %td\n",                                 \
               (unsigned)(FACTOR), base, k, res_idx, res_byte);                \
    }                                                                          \
                                                                               \
    /* 3b. PTR_SUB_OFF: p - k strictly within [0, PTR_ARR_LEN] */              \
    for (size_t bi = 0; bi < nkeys; bi++) {                                    \
        ptrdiff_t base = (ptrdiff_t)key_idx[bi];                               \
        const ptrdiff_t ks[] = { -32, -16, -7, -1, 0, 1, 7, 16, 32 };          \
        for (size_t ki = 0; ki < sizeof(ks) / sizeof(ks[0]); ki++) {           \
            ptrdiff_t k = ks[ki];                                              \
            if (base - k < 0 || base - k > PTR_ARR_LEN) continue;              \
            ELEM_T *volatile vp = arr_a + base;                                \
            volatile ptrdiff_t vk = k;                                         \
            ELEM_T *q = vp - vk;                                               \
            ptrdiff_t res_idx = q - arr_a;                                     \
            ptrdiff_t res_byte = (const char *)q - (const char *)arr_a;        \
            printf("PTR_SUB_OFF %u %td %td %td %td\n",                         \
                   (unsigned)(FACTOR), base, k, res_idx, res_byte);            \
        }                                                                      \
    }                                                                          \
    for (size_t t = 0; t < 120u; t++) {                                        \
        ptrdiff_t base = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);              \
        ptrdiff_t target = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);            \
        ptrdiff_t k = base - target;                                           \
        ELEM_T *volatile vp = arr_a + base;                                    \
        volatile ptrdiff_t vk = k;                                             \
        ELEM_T *q = vp - vk;                                                   \
        ptrdiff_t res_idx = q - arr_a;                                         \
        ptrdiff_t res_byte = (const char *)q - (const char *)arr_a;            \
        printf("PTR_SUB_OFF %u %td %td %td %td\n",                             \
               (unsigned)(FACTOR), base, k, res_idx, res_byte);                \
    }                                                                          \
                                                                               \
    /* 3c. PTR_DIFF: same-base p1 - p2 including one-past-the-end */           \
    for (size_t i = 0; i < nkeys; i++) {                                       \
        for (size_t j = 0; j < nkeys; j++) {                                   \
            ptrdiff_t i1 = (ptrdiff_t)key_idx[i];                              \
            ptrdiff_t i2 = (ptrdiff_t)key_idx[j];                              \
            ELEM_T *volatile p1 = arr_a + i1;                                  \
            ELEM_T *volatile p2 = arr_a + i2;                                  \
            ptrdiff_t ediff = p1 - p2;                                         \
            ptrdiff_t bdiff = (const char *)p1 - (const char *)p2;             \
            printf("PTR_DIFF %u %td %td %td %td\n",                            \
                   (unsigned)(FACTOR), i1, i2, ediff, bdiff);                  \
        }                                                                      \
    }                                                                          \
    for (size_t t = 0; t < 120u; t++) {                                        \
        ptrdiff_t i1 = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);                \
        ptrdiff_t i2 = (ptrdiff_t)next_range(PTR_ARR_LEN + 1u);                \
        ELEM_T *volatile p1 = arr_a + i1;                                      \
        ELEM_T *volatile p2 = arr_a + i2;                                      \
        ptrdiff_t ediff = p1 - p2;                                             \
        ptrdiff_t bdiff = (const char *)p1 - (const char *)p2;                 \
        printf("PTR_DIFF %u %td %td %td %td\n",                                \
               (unsigned)(FACTOR), i1, i2, ediff, bdiff);                      \
    }                                                                          \
                                                                               \
    /* 3d. PTR_CMP same-base: <, <=, >, >=, ==, != including one-past-end */   \
    const size_t cmp_idx[] = { 0u, 1u, 15u, 31u, PTR_ARR_LEN };                \
    const size_t ncmp = sizeof(cmp_idx) / sizeof(cmp_idx[0]);                  \
    for (size_t i = 0; i < ncmp; i++) {                                        \
        for (size_t j = 0; j < ncmp; j++) {                                    \
            size_t i1 = cmp_idx[i];                                            \
            size_t i2 = cmp_idx[j];                                            \
            ELEM_T *volatile p1 = arr_a + i1;                                  \
            ELEM_T *volatile p2 = arr_a + i2;                                  \
            size_t o1 = i1 * (size_t)(FACTOR);                                 \
            size_t o2 = i2 * (size_t)(FACTOR);                                 \
            printf("PTR_CMP same %u A %zu A %zu lt %d\n", (unsigned)(FACTOR), o1, o2, (p1 <  p2) ? 1 : 0); \
            printf("PTR_CMP same %u A %zu A %zu le %d\n", (unsigned)(FACTOR), o1, o2, (p1 <= p2) ? 1 : 0); \
            printf("PTR_CMP same %u A %zu A %zu gt %d\n", (unsigned)(FACTOR), o1, o2, (p1 >  p2) ? 1 : 0); \
            printf("PTR_CMP same %u A %zu A %zu ge %d\n", (unsigned)(FACTOR), o1, o2, (p1 >= p2) ? 1 : 0); \
            printf("PTR_CMP same %u A %zu A %zu eq %d\n", (unsigned)(FACTOR), o1, o2, (p1 == p2) ? 1 : 0); \
            printf("PTR_CMP same %u A %zu A %zu ne %d\n", (unsigned)(FACTOR), o1, o2, (p1 != p2) ? 1 : 0); \
        }                                                                      \
    }                                                                          \
                                                                               \
    /* 3e. PTR_CMP null: p == NULL, p != NULL, NULL == p, NULL != p, NULL==NULL */ \
    ELEM_T *volatile pnull1 = NULL;                                            \
    ELEM_T *volatile pnull2 = NULL;                                            \
    printf("PTR_CMP null %u NULL 0 NULL 0 eq %d\n", (unsigned)(FACTOR), (pnull1 == pnull2) ? 1 : 0); \
    printf("PTR_CMP null %u NULL 0 NULL 0 ne %d\n", (unsigned)(FACTOR), (pnull1 != pnull2) ? 1 : 0); \
    for (size_t i = 0; i < ncmp; i++) {                                        \
        size_t i1 = cmp_idx[i];                                                \
        ELEM_T *volatile p1 = arr_a + i1;                                      \
        size_t o1 = i1 * (size_t)(FACTOR);                                     \
        printf("PTR_CMP null %u A %zu NULL 0 eq %d\n", (unsigned)(FACTOR), o1, (p1 == pnull1) ? 1 : 0); \
        printf("PTR_CMP null %u A %zu NULL 0 ne %d\n", (unsigned)(FACTOR), o1, (p1 != pnull1) ? 1 : 0); \
        printf("PTR_CMP null %u NULL 0 A %zu eq %d\n", (unsigned)(FACTOR), o1, (pnull1 == p1) ? 1 : 0); \
        printf("PTR_CMP null %u NULL 0 A %zu ne %d\n", (unsigned)(FACTOR), o1, (pnull1 != p1) ? 1 : 0); \
    }                                                                          \
                                                                               \
    /* 3f. PTR_CMP distinct-base: strictly in-bounds (0 <= idx < PTR_ARR_LEN)  \
       to avoid C99 6.5.9p6 adjacent one-past-the-end aliasing ambiguity. */   \
    const size_t in_idx[] = { 0u, 1u, 15u, 31u };                              \
    const size_t nin = sizeof(in_idx) / sizeof(in_idx[0]);                     \
    for (size_t i = 0; i < nin; i++) {                                         \
        for (size_t j = 0; j < nin; j++) {                                     \
            size_t i1 = in_idx[i];                                             \
            size_t i2 = in_idx[j];                                             \
            ELEM_T *volatile pa = arr_a + i1;                                  \
            ELEM_T *volatile pb = arr_b + i2;                                  \
            size_t o1 = i1 * (size_t)(FACTOR);                                 \
            size_t o2 = i2 * (size_t)(FACTOR);                                 \
            printf("PTR_CMP distinct %u A %zu B %zu eq %d\n", (unsigned)(FACTOR), o1, o2, (pa == pb) ? 1 : 0); \
            printf("PTR_CMP distinct %u A %zu B %zu ne %d\n", (unsigned)(FACTOR), o1, o2, (pa != pb) ? 1 : 0); \
        }                                                                      \
    }                                                                          \
}

DEFINE_PTR_SWEEP(sweep_ptr_1, uint8_t,  1u)
DEFINE_PTR_SWEEP(sweep_ptr_2, uint16_t, 2u)
DEFINE_PTR_SWEEP(sweep_ptr_4, uint32_t, 4u)
DEFINE_PTR_SWEEP(sweep_ptr_8, uint64_t, 8u)

static void sweep_pointers(void) {
    sweep_ptr_1();
    sweep_ptr_2();
    sweep_ptr_4();
    sweep_ptr_8();
}

/* =========================================================================
 * Category 4: Scalar integer casts, arithmetic, shifts, bitwise ops, compares
 *   ICAST  <src_ty> <dst_ty> <src_val> <dst_val>
 *   IARITH <ty> <op> <a> <b> <res>
 *   ISHIFT <ty> <op> <a> <shift> <res>
 *   IBIT   <ty> <op> <a> <b> <res>
 *   IBIT1  <ty> not <a> <res>
 *   ICMP   <ty> <op> <a> <b> <res>
 * ========================================================================= */

static bool i64_add_safe(int64_t a, int64_t b) {
    if (b > 0) return a <= INT64_MAX - b;
    if (b < 0) return a >= INT64_MIN - b;
    return true;
}

static bool i64_sub_safe(int64_t a, int64_t b) {
    if (b < 0) return a <= INT64_MAX + b;
    if (b > 0) return a >= INT64_MIN + b;
    return true;
}

static bool i64_mul_safe(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return true;
    if (a > 0 && b > 0) return a <= INT64_MAX / b;
    if (a > 0 && b < 0) return b >= INT64_MIN / a;
    if (a < 0 && b > 0) return a >= INT64_MIN / b;
    return a >= INT64_MAX / b;
}

static bool i64_div_safe(int64_t a, int64_t b) {
    return b != 0 && !(a == INT64_MIN && b == -1);
}

/* Emit casts from an unsigned 64-bit value (already narrowed to src_ty) to all 8 types.
   Unsigned destinations always wrap per C99 6.3.1.3p2; signed destinations are emitted
   only when the value is representable in the target signed type (C99 6.3.1.3p1). */
static void emit_icast_from_u(const char *src_ty, uint64_t v) {
    volatile uint64_t vv = v;
    volatile uint8_t  r_u8  = (uint8_t)vv;
    volatile uint16_t r_u16 = (uint16_t)vv;
    volatile uint32_t r_u32 = (uint32_t)vv;
    volatile uint64_t r_u64 = (uint64_t)vv;
    printf("ICAST %s u8 %" PRIu64 " %" PRIu64 "\n",  src_ty, v, (uint64_t)r_u8);
    printf("ICAST %s u16 %" PRIu64 " %" PRIu64 "\n", src_ty, v, (uint64_t)r_u16);
    printf("ICAST %s u32 %" PRIu64 " %" PRIu64 "\n", src_ty, v, (uint64_t)r_u32);
    printf("ICAST %s u64 %" PRIu64 " %" PRIu64 "\n", src_ty, v, r_u64);

    if (v <= (uint64_t)INT8_MAX) {
        volatile int8_t r_i8 = (int8_t)vv;
        printf("ICAST %s i8 %" PRIu64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i8);
    }
    if (v <= (uint64_t)INT16_MAX) {
        volatile int16_t r_i16 = (int16_t)vv;
        printf("ICAST %s i16 %" PRIu64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i16);
    }
    if (v <= (uint64_t)INT32_MAX) {
        volatile int32_t r_i32 = (int32_t)vv;
        printf("ICAST %s i32 %" PRIu64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i32);
    }
    if (v <= (uint64_t)INT64_MAX) {
        volatile int64_t r_i64 = (int64_t)vv;
        printf("ICAST %s i64 %" PRIu64 " %" PRId64 "\n", src_ty, v, r_i64);
    }
}

static void emit_icast_from_s(const char *src_ty, int64_t v) {
    volatile int64_t vv = v;
    volatile uint8_t  r_u8  = (uint8_t)vv;
    volatile uint16_t r_u16 = (uint16_t)vv;
    volatile uint32_t r_u32 = (uint32_t)vv;
    volatile uint64_t r_u64 = (uint64_t)vv;
    printf("ICAST %s u8 %" PRId64 " %" PRIu64 "\n",  src_ty, v, (uint64_t)r_u8);
    printf("ICAST %s u16 %" PRId64 " %" PRIu64 "\n", src_ty, v, (uint64_t)r_u16);
    printf("ICAST %s u32 %" PRId64 " %" PRIu64 "\n", src_ty, v, (uint64_t)r_u32);
    printf("ICAST %s u64 %" PRId64 " %" PRIu64 "\n", src_ty, v, r_u64);

    if (v >= INT8_MIN && v <= INT8_MAX) {
        volatile int8_t r_i8 = (int8_t)vv;
        printf("ICAST %s i8 %" PRId64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i8);
    }
    if (v >= INT16_MIN && v <= INT16_MAX) {
        volatile int16_t r_i16 = (int16_t)vv;
        printf("ICAST %s i16 %" PRId64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i16);
    }
    if (v >= INT32_MIN && v <= INT32_MAX) {
        volatile int32_t r_i32 = (int32_t)vv;
        printf("ICAST %s i32 %" PRId64 " %" PRId64 "\n", src_ty, v, (int64_t)r_i32);
    }
    volatile int64_t r_i64 = (int64_t)vv;
    printf("ICAST %s i64 %" PRId64 " %" PRId64 "\n", src_ty, v, r_i64);
}

static void sweep_int_casts(void) {
    const uint8_t  u8s[]  = { 0u, 1u, 127u, 128u, 254u, 255u };
    const int8_t   i8s[]  = { INT8_MIN, -1, 0, 1, INT8_MAX };
    const uint16_t u16s[] = { 0u, 1u, 127u, 128u, 255u, 256u, 32767u, 32768u, 65535u };
    const int16_t  i16s[] = { INT16_MIN, -129, -128, -1, 0, 1, 127, 128, INT16_MAX };
    const uint32_t u32s[] = { 0u, 1u, 127u, 255u, 32767u, 65535u, 2147483647u, 2147483648u, UINT32_MAX };
    const int32_t  i32s[] = { INT32_MIN, -32769, -32768, -128, -1, 0, 1, 127, 32767, INT32_MAX };
    const uint64_t u64s[] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(127), UINT64_C(255),
        UINT64_C(32767), UINT64_C(65535), UINT64_C(2147483647), UINT64_C(4294967295),
        UINT64_C(9223372036854775807), UINT64_C(9223372036854775808), UINT64_MAX
    };
    const int64_t i64s[] = {
        INT64_MIN, INT64_C(-2147483649), INT64_C(-2147483648),
        INT64_C(-32768), INT64_C(-128), INT64_C(-1), INT64_C(0), INT64_C(1),
        INT64_C(127), INT64_C(32767), INT64_C(2147483647), INT64_MAX
    };

    for (size_t i = 0; i < sizeof(u8s)  / sizeof(u8s[0]);  i++) emit_icast_from_u("u8",  u8s[i]);
    for (size_t i = 0; i < sizeof(i8s)  / sizeof(i8s[0]);  i++) emit_icast_from_s("i8",  i8s[i]);
    for (size_t i = 0; i < sizeof(u16s) / sizeof(u16s[0]); i++) emit_icast_from_u("u16", u16s[i]);
    for (size_t i = 0; i < sizeof(i16s) / sizeof(i16s[0]); i++) emit_icast_from_s("i16", i16s[i]);
    for (size_t i = 0; i < sizeof(u32s) / sizeof(u32s[0]); i++) emit_icast_from_u("u32", u32s[i]);
    for (size_t i = 0; i < sizeof(i32s) / sizeof(i32s[0]); i++) emit_icast_from_s("i32", i32s[i]);
    for (size_t i = 0; i < sizeof(u64s) / sizeof(u64s[0]); i++) emit_icast_from_u("u64", u64s[i]);
    for (size_t i = 0; i < sizeof(i64s) / sizeof(i64s[0]); i++) emit_icast_from_s("i64", i64s[i]);

    /* Seeded random integer casts */
    for (size_t k = 0; k < 25u; k++) {
        uint64_t r = next_u64();
        int64_t sr = 0;
        memcpy(&sr, &r, sizeof(sr));
        emit_icast_from_u("u32", (uint32_t)r);
        emit_icast_from_u("u64", r);
        emit_icast_from_s("i64", sr);
    }
}

/* Unsigned arithmetic, shifts, bitwise, comparisons for u8/u16/u32/u64.
   Note: For u8 and u16 we promote explicitly to uint32_t before mul/shl
   so C99 integer promotion to signed int can never overflow. */
static void sweep_unsigned_ops(void) {
    /* u8 */
    const uint8_t u8v[] = { 0u, 1u, 2u, 7u, 15u, 127u, 128u, 254u, 255u };
    const size_t nu8 = sizeof(u8v) / sizeof(u8v[0]);
    for (size_t i = 0; i < nu8; i++) {
        volatile uint8_t va = u8v[i];
        uint8_t a = va;
        uint8_t rnot = (uint8_t)(~(uint32_t)a);
        printf("IBIT1 u8 not %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)rnot);
        for (unsigned s = 0u; s < 8u; s++) {
            uint8_t shl = (uint8_t)((uint32_t)a << s);
            uint8_t shr = (uint8_t)((uint32_t)a >> s);
            printf("ISHIFT u8 shl %" PRIu64 " %u %" PRIu64 "\n", (uint64_t)a, s, (uint64_t)shl);
            printf("ISHIFT u8 shr %" PRIu64 " %u %" PRIu64 "\n", (uint64_t)a, s, (uint64_t)shr);
        }
        for (size_t j = 0; j < nu8; j++) {
            volatile uint8_t vb = u8v[j];
            uint8_t b = vb;
            uint8_t radd = (uint8_t)((uint32_t)a + (uint32_t)b);
            uint8_t rsub = (uint8_t)((uint32_t)a - (uint32_t)b);
            uint8_t rmul = (uint8_t)((uint32_t)a * (uint32_t)b);
            printf("IARITH u8 add %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)radd);
            printf("IARITH u8 sub %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rsub);
            printf("IARITH u8 mul %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rmul);
            if (b != 0u) {
                uint8_t rdiv = (uint8_t)(a / b);
                uint8_t rrem = (uint8_t)(a % b);
                printf("IARITH u8 div %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rdiv);
                printf("IARITH u8 rem %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rrem);
            }
            if ((i + j) % 2u == 0u) {
                printf("IBIT u8 and %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)(uint8_t)(a & b));
                printf("IBIT u8 or %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",  (uint64_t)a, (uint64_t)b, (uint64_t)(uint8_t)(a | b));
                printf("IBIT u8 xor %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)(uint8_t)(a ^ b));
            }
            if (i < 5u && j < 5u) {
                printf("ICMP u8 lt %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a <  b) ? 1 : 0);
                printf("ICMP u8 le %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a <= b) ? 1 : 0);
                printf("ICMP u8 gt %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a >  b) ? 1 : 0);
                printf("ICMP u8 ge %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a >= b) ? 1 : 0);
                printf("ICMP u8 eq %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a == b) ? 1 : 0);
                printf("ICMP u8 ne %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a != b) ? 1 : 0);
            }
        }
    }

    /* u16 */
    const uint16_t u16v[] = { 0u, 1u, 255u, 256u, 32767u, 32768u, 65534u, 65535u };
    const size_t nu16 = sizeof(u16v) / sizeof(u16v[0]);
    const unsigned s16[] = { 0u, 1u, 7u, 8u, 14u, 15u };
    for (size_t i = 0; i < nu16; i++) {
        volatile uint16_t va = u16v[i];
        uint16_t a = va;
        uint16_t rnot = (uint16_t)(~(uint32_t)a);
        printf("IBIT1 u16 not %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)rnot);
        for (size_t si = 0; si < sizeof(s16) / sizeof(s16[0]); si++) {
            unsigned s = s16[si];
            uint16_t shl = (uint16_t)((uint32_t)a << s);
            uint16_t shr = (uint16_t)((uint32_t)a >> s);
            printf("ISHIFT u16 shl %" PRIu64 " %u %" PRIu64 "\n", (uint64_t)a, s, (uint64_t)shl);
            printf("ISHIFT u16 shr %" PRIu64 " %u %" PRIu64 "\n", (uint64_t)a, s, (uint64_t)shr);
        }
        for (size_t j = 0; j < nu16; j++) {
            volatile uint16_t vb = u16v[j];
            uint16_t b = vb;
            uint16_t radd = (uint16_t)((uint32_t)a + (uint32_t)b);
            uint16_t rsub = (uint16_t)((uint32_t)a - (uint32_t)b);
            uint16_t rmul = (uint16_t)((uint32_t)a * (uint32_t)b);
            printf("IARITH u16 add %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)radd);
            printf("IARITH u16 sub %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rsub);
            printf("IARITH u16 mul %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rmul);
            if (b != 0u) {
                uint16_t rdiv = (uint16_t)(a / b);
                uint16_t rrem = (uint16_t)(a % b);
                printf("IARITH u16 div %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rdiv);
                printf("IARITH u16 rem %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)rrem);
            }
            if ((i + j) % 2u == 0u) {
                printf("IBIT u16 and %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)(uint16_t)(a & b));
                printf("IBIT u16 or %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",  (uint64_t)a, (uint64_t)b, (uint64_t)(uint16_t)(a | b));
                printf("IBIT u16 xor %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", (uint64_t)a, (uint64_t)b, (uint64_t)(uint16_t)(a ^ b));
            }
            if (i < 4u && j < 4u) {
                printf("ICMP u16 lt %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a <  b) ? 1 : 0);
                printf("ICMP u16 le %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a <= b) ? 1 : 0);
                printf("ICMP u16 gt %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a >  b) ? 1 : 0);
                printf("ICMP u16 ge %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a >= b) ? 1 : 0);
                printf("ICMP u16 eq %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a == b) ? 1 : 0);
                printf("ICMP u16 ne %" PRIu64 " %" PRIu64 " %d\n", (uint64_t)a, (uint64_t)b, (a != b) ? 1 : 0);
            }
        }
    }

    /* u32 */
    const uint32_t u32v[] = {
        0u, 1u, 7u, 65535u, 65536u,
        UINT32_C(0x7fffffff), UINT32_C(0x80000000),
        UINT32_C(0xdeadbeef), UINT32_MAX - 1u, UINT32_MAX
    };
    const size_t nu32 = sizeof(u32v) / sizeof(u32v[0]);
    const unsigned s32[] = { 0u, 1u, 7u, 15u, 16u, 30u, 31u };
    for (size_t i = 0; i < nu32; i++) {
        volatile uint32_t va = u32v[i];
        uint32_t a = va;
        printf("IBIT1 u32 not %" PRIu32 " %" PRIu32 "\n", a, (uint32_t)(~a));
        for (size_t si = 0; si < sizeof(s32) / sizeof(s32[0]); si++) {
            unsigned s = s32[si];
            printf("ISHIFT u32 shl %" PRIu32 " %u %" PRIu32 "\n", a, s, (uint32_t)(a << s));
            printf("ISHIFT u32 shr %" PRIu32 " %u %" PRIu32 "\n", a, s, (uint32_t)(a >> s));
        }
        for (size_t j = 0; j < nu32; j++) {
            volatile uint32_t vb = u32v[j];
            uint32_t b = vb;
            printf("IARITH u32 add %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a + b));
            printf("IARITH u32 sub %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a - b));
            printf("IARITH u32 mul %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a * b));
            if (b != 0u) {
                printf("IARITH u32 div %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a / b));
                printf("IARITH u32 rem %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a % b));
            }
            if ((i + j) % 2u == 0u) {
                printf("IBIT u32 and %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a & b));
                printf("IBIT u32 or %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",  a, b, (uint32_t)(a | b));
                printf("IBIT u32 xor %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a, b, (uint32_t)(a ^ b));
            }
            if (i < 5u && j < 5u) {
                printf("ICMP u32 lt %" PRIu32 " %" PRIu32 " %d\n", a, b, (a <  b) ? 1 : 0);
                printf("ICMP u32 le %" PRIu32 " %" PRIu32 " %d\n", a, b, (a <= b) ? 1 : 0);
                printf("ICMP u32 gt %" PRIu32 " %" PRIu32 " %d\n", a, b, (a >  b) ? 1 : 0);
                printf("ICMP u32 ge %" PRIu32 " %" PRIu32 " %d\n", a, b, (a >= b) ? 1 : 0);
                printf("ICMP u32 eq %" PRIu32 " %" PRIu32 " %d\n", a, b, (a == b) ? 1 : 0);
                printf("ICMP u32 ne %" PRIu32 " %" PRIu32 " %d\n", a, b, (a != b) ? 1 : 0);
            }
        }
    }

    /* u64 */
    const uint64_t u64v[] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(7),
        UINT64_C(0xffffffff), UINT64_C(0x100000000),
        UINT64_C(0x7fffffffffffffff), UINT64_C(0x8000000000000000),
        UINT64_C(0x0123456789abcdef), UINT64_MAX - UINT64_C(1), UINT64_MAX
    };
    const size_t nu64 = sizeof(u64v) / sizeof(u64v[0]);
    const unsigned s64[] = { 0u, 1u, 7u, 31u, 32u, 62u, 63u };
    for (size_t i = 0; i < nu64; i++) {
        volatile uint64_t va = u64v[i];
        uint64_t a = va;
        printf("IBIT1 u64 not %" PRIu64 " %" PRIu64 "\n", a, (uint64_t)(~a));
        for (size_t si = 0; si < sizeof(s64) / sizeof(s64[0]); si++) {
            unsigned s = s64[si];
            printf("ISHIFT u64 shl %" PRIu64 " %u %" PRIu64 "\n", a, s, (uint64_t)(a << s));
            printf("ISHIFT u64 shr %" PRIu64 " %u %" PRIu64 "\n", a, s, (uint64_t)(a >> s));
        }
        for (size_t j = 0; j < nu64; j++) {
            volatile uint64_t vb = u64v[j];
            uint64_t b = vb;
            printf("IARITH u64 add %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a + b));
            printf("IARITH u64 sub %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a - b));
            printf("IARITH u64 mul %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a * b));
            if (b != 0u) {
                printf("IARITH u64 div %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a / b));
                printf("IARITH u64 rem %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a % b));
            }
            if ((i + j) % 2u == 0u) {
                printf("IBIT u64 and %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a & b));
                printf("IBIT u64 or %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",  a, b, (uint64_t)(a | b));
                printf("IBIT u64 xor %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a, b, (uint64_t)(a ^ b));
            }
            if (i < 5u && j < 5u) {
                printf("ICMP u64 lt %" PRIu64 " %" PRIu64 " %d\n", a, b, (a <  b) ? 1 : 0);
                printf("ICMP u64 le %" PRIu64 " %" PRIu64 " %d\n", a, b, (a <= b) ? 1 : 0);
                printf("ICMP u64 gt %" PRIu64 " %" PRIu64 " %d\n", a, b, (a >  b) ? 1 : 0);
                printf("ICMP u64 ge %" PRIu64 " %" PRIu64 " %d\n", a, b, (a >= b) ? 1 : 0);
                printf("ICMP u64 eq %" PRIu64 " %" PRIu64 " %d\n", a, b, (a == b) ? 1 : 0);
                printf("ICMP u64 ne %" PRIu64 " %" PRIu64 " %d\n", a, b, (a != b) ? 1 : 0);
            }
        }
    }
}

/* Signed arithmetic (strictly non-overflowing), shifts (non-negative non-overflowing
   shl; arithmetic shr), bitwise ops, and comparisons for i8/i16/i32/i64. */
static void sweep_signed_ops(void) {
    /* i8 */
    const int8_t i8v[] = { INT8_MIN, -100, -7, -1, 0, 1, 7, 100, INT8_MAX };
    const size_t ni8 = sizeof(i8v) / sizeof(i8v[0]);
    for (size_t i = 0; i < ni8; i++) {
        volatile int8_t va = i8v[i];
        int8_t a = va;
        if (a >= 0) {
            for (unsigned s = 0u; s < 8u; s++) {
                if ((int64_t)a <= ((int64_t)INT8_MAX >> s)) {
                    int8_t shl = (int8_t)((int)a << s);
                    printf("ISHIFT i8 shl %" PRId64 " %u %" PRId64 "\n", (int64_t)a, s, (int64_t)shl);
                }
                int8_t shr = (int8_t)((int)a >> s);
                printf("ISHIFT i8 shr %" PRId64 " %u %" PRId64 "\n", (int64_t)a, s, (int64_t)shr);
            }
        }
        for (size_t j = 0; j < ni8; j++) {
            volatile int8_t vb = i8v[j];
            int8_t b = vb;
            int64_t s_add = (int64_t)a + (int64_t)b;
            int64_t s_sub = (int64_t)a - (int64_t)b;
            int64_t s_mul = (int64_t)a * (int64_t)b;
            if (s_add >= INT8_MIN && s_add <= INT8_MAX) {
                int8_t r = (int8_t)((int)a + (int)b);
                printf("IARITH i8 add %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (s_sub >= INT8_MIN && s_sub <= INT8_MAX) {
                int8_t r = (int8_t)((int)a - (int)b);
                printf("IARITH i8 sub %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (s_mul >= INT8_MIN && s_mul <= INT8_MAX) {
                int8_t r = (int8_t)((int)a * (int)b);
                printf("IARITH i8 mul %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (b != 0 && !(a == INT8_MIN && b == -1)) {
                int8_t rd = (int8_t)((int)a / (int)b);
                int8_t rr = (int8_t)((int)a % (int)b);
                printf("IARITH i8 div %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)rd);
                printf("IARITH i8 rem %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)rr);
            }
            if (i < 5u && j < 5u) {
                printf("ICMP i8 lt %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a <  b) ? 1 : 0);
                printf("ICMP i8 le %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a <= b) ? 1 : 0);
                printf("ICMP i8 gt %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a >  b) ? 1 : 0);
                printf("ICMP i8 ge %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a >= b) ? 1 : 0);
                printf("ICMP i8 eq %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a == b) ? 1 : 0);
                printf("ICMP i8 ne %" PRId64 " %" PRId64 " %d\n", (int64_t)a, (int64_t)b, (a != b) ? 1 : 0);
            }
        }
    }

    /* i16 */
    const int16_t i16v[] = { INT16_MIN, -1000, -7, -1, 0, 1, 7, 1000, INT16_MAX };
    const size_t ni16 = sizeof(i16v) / sizeof(i16v[0]);
    const unsigned s16[] = { 0u, 1u, 7u, 8u, 14u, 15u };
    for (size_t i = 0; i < ni16; i++) {
        volatile int16_t va = i16v[i];
        int16_t a = va;
        if (a >= 0) {
            for (size_t si = 0; si < sizeof(s16) / sizeof(s16[0]); si++) {
                unsigned s = s16[si];
                if ((int64_t)a <= ((int64_t)INT16_MAX >> s)) {
                    int16_t shl = (int16_t)((int)a << s);
                    printf("ISHIFT i16 shl %" PRId64 " %u %" PRId64 "\n", (int64_t)a, s, (int64_t)shl);
                }
                int16_t shr = (int16_t)((int)a >> s);
                printf("ISHIFT i16 shr %" PRId64 " %u %" PRId64 "\n", (int64_t)a, s, (int64_t)shr);
            }
        }
        for (size_t j = 0; j < ni16; j++) {
            volatile int16_t vb = i16v[j];
            int16_t b = vb;
            int64_t s_add = (int64_t)a + (int64_t)b;
            int64_t s_sub = (int64_t)a - (int64_t)b;
            int64_t s_mul = (int64_t)a * (int64_t)b;
            if (s_add >= INT16_MIN && s_add <= INT16_MAX) {
                int16_t r = (int16_t)((int)a + (int)b);
                printf("IARITH i16 add %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (s_sub >= INT16_MIN && s_sub <= INT16_MAX) {
                int16_t r = (int16_t)((int)a - (int)b);
                printf("IARITH i16 sub %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (s_mul >= INT16_MIN && s_mul <= INT16_MAX) {
                int16_t r = (int16_t)((int)a * (int)b);
                printf("IARITH i16 mul %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)r);
            }
            if (b != 0 && !(a == INT16_MIN && b == -1)) {
                int16_t rd = (int16_t)((int)a / (int)b);
                int16_t rr = (int16_t)((int)a % (int)b);
                printf("IARITH i16 div %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)rd);
                printf("IARITH i16 rem %" PRId64 " %" PRId64 " %" PRId64 "\n", (int64_t)a, (int64_t)b, (int64_t)rr);
            }
        }
    }

    /* i32 */
    const int32_t i32v[] = {
        INT32_MIN, -100000, -7, -1, 0, 1, 7, 100000, INT32_MAX - 1, INT32_MAX
    };
    const size_t ni32 = sizeof(i32v) / sizeof(i32v[0]);
    const unsigned s32[] = { 0u, 1u, 7u, 15u, 16u, 30u, 31u };
    for (size_t i = 0; i < ni32; i++) {
        volatile int32_t va = i32v[i];
        int32_t a = va;
        if (a >= 0) {
            for (size_t si = 0; si < sizeof(s32) / sizeof(s32[0]); si++) {
                unsigned s = s32[si];
                if ((int64_t)a <= ((int64_t)INT32_MAX >> s)) {
                    int32_t shl = a << s;
                    printf("ISHIFT i32 shl %" PRId32 " %u %" PRId32 "\n", a, s, shl);
                }
                int32_t shr = a >> s;
                printf("ISHIFT i32 shr %" PRId32 " %u %" PRId32 "\n", a, s, shr);
            }
        }
        for (size_t j = 0; j < ni32; j++) {
            volatile int32_t vb = i32v[j];
            int32_t b = vb;
            int64_t s_add = (int64_t)a + (int64_t)b;
            int64_t s_sub = (int64_t)a - (int64_t)b;
            int64_t s_mul = (int64_t)a * (int64_t)b;
            if (s_add >= INT32_MIN && s_add <= INT32_MAX) {
                int32_t r = a + b;
                printf("IARITH i32 add %" PRId32 " %" PRId32 " %" PRId32 "\n", a, b, r);
            }
            if (s_sub >= INT32_MIN && s_sub <= INT32_MAX) {
                int32_t r = a - b;
                printf("IARITH i32 sub %" PRId32 " %" PRId32 " %" PRId32 "\n", a, b, r);
            }
            if (s_mul >= INT32_MIN && s_mul <= INT32_MAX) {
                int32_t r = a * b;
                printf("IARITH i32 mul %" PRId32 " %" PRId32 " %" PRId32 "\n", a, b, r);
            }
            if (b != 0 && !(a == INT32_MIN && b == -1)) {
                int32_t rd = a / b;
                int32_t rr = a % b;
                printf("IARITH i32 div %" PRId32 " %" PRId32 " %" PRId32 "\n", a, b, rd);
                printf("IARITH i32 rem %" PRId32 " %" PRId32 " %" PRId32 "\n", a, b, rr);
            }
            if (i < 5u && j < 5u) {
                printf("ICMP i32 lt %" PRId32 " %" PRId32 " %d\n", a, b, (a <  b) ? 1 : 0);
                printf("ICMP i32 le %" PRId32 " %" PRId32 " %d\n", a, b, (a <= b) ? 1 : 0);
                printf("ICMP i32 gt %" PRId32 " %" PRId32 " %d\n", a, b, (a >  b) ? 1 : 0);
                printf("ICMP i32 ge %" PRId32 " %" PRId32 " %d\n", a, b, (a >= b) ? 1 : 0);
                printf("ICMP i32 eq %" PRId32 " %" PRId32 " %d\n", a, b, (a == b) ? 1 : 0);
                printf("ICMP i32 ne %" PRId32 " %" PRId32 " %d\n", a, b, (a != b) ? 1 : 0);
            }
        }
    }

    /* i64 */
    const int64_t i64v[] = {
        INT64_MIN, INT64_C(-1000000000), INT64_C(-7), INT64_C(-1),
        INT64_C(0), INT64_C(1), INT64_C(7), INT64_C(1000000000),
        INT64_MAX - 1, INT64_MAX
    };
    const size_t ni64 = sizeof(i64v) / sizeof(i64v[0]);
    const unsigned s64[] = { 0u, 1u, 7u, 31u, 32u, 62u, 63u };
    for (size_t i = 0; i < ni64; i++) {
        volatile int64_t va = i64v[i];
        int64_t a = va;
        if (a >= 0) {
            for (size_t si = 0; si < sizeof(s64) / sizeof(s64[0]); si++) {
                unsigned s = s64[si];
                if (a <= (INT64_MAX >> s)) {
                    int64_t shl = a << s;
                    printf("ISHIFT i64 shl %" PRId64 " %u %" PRId64 "\n", a, s, shl);
                }
                int64_t shr = a >> s;
                printf("ISHIFT i64 shr %" PRId64 " %u %" PRId64 "\n", a, s, shr);
            }
        }
        for (size_t j = 0; j < ni64; j++) {
            volatile int64_t vb = i64v[j];
            int64_t b = vb;
            if (i64_add_safe(a, b)) {
                int64_t r = a + b;
                printf("IARITH i64 add %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, r);
            }
            if (i64_sub_safe(a, b)) {
                int64_t r = a - b;
                printf("IARITH i64 sub %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, r);
            }
            if (i64_mul_safe(a, b)) {
                int64_t r = a * b;
                printf("IARITH i64 mul %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, r);
            }
            if (i64_div_safe(a, b)) {
                int64_t rd = a / b;
                int64_t rr = a % b;
                printf("IARITH i64 div %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, rd);
                printf("IARITH i64 rem %" PRId64 " %" PRId64 " %" PRId64 "\n", a, b, rr);
            }
            if (i < 5u && j < 5u) {
                printf("ICMP i64 lt %" PRId64 " %" PRId64 " %d\n", a, b, (a <  b) ? 1 : 0);
                printf("ICMP i64 le %" PRId64 " %" PRId64 " %d\n", a, b, (a <= b) ? 1 : 0);
                printf("ICMP i64 gt %" PRId64 " %" PRId64 " %d\n", a, b, (a >  b) ? 1 : 0);
                printf("ICMP i64 ge %" PRId64 " %" PRId64 " %d\n", a, b, (a >= b) ? 1 : 0);
                printf("ICMP i64 eq %" PRId64 " %" PRId64 " %d\n", a, b, (a == b) ? 1 : 0);
                printf("ICMP i64 ne %" PRId64 " %" PRId64 " %d\n", a, b, (a != b) ? 1 : 0);
            }
        }
    }

    /* Seeded random unsigned 32/64-bit arithmetic, shifts, and bitwise ops */
    for (size_t k = 0; k < 200u; k++) {
        uint64_t r1 = next_u64();
        uint64_t r2 = next_u64();
        volatile uint32_t va32 = (uint32_t)r1;
        volatile uint32_t vb32 = (uint32_t)r2;
        uint32_t a32 = va32, b32 = vb32;
        unsigned sh32 = (unsigned)(r2 & 31u);

        printf("IARITH u32 add %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 + b32));
        printf("IARITH u32 sub %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 - b32));
        printf("IARITH u32 mul %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 * b32));
        if (b32 != 0u) {
            printf("IARITH u32 div %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 / b32));
            printf("IARITH u32 rem %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 % b32));
        }
        printf("ISHIFT u32 shl %" PRIu32 " %u %" PRIu32 "\n", a32, sh32, (uint32_t)(a32 << sh32));
        printf("ISHIFT u32 shr %" PRIu32 " %u %" PRIu32 "\n", a32, sh32, (uint32_t)(a32 >> sh32));
        printf("IBIT u32 and %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 & b32));
        printf("IBIT u32 or %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",  a32, b32, (uint32_t)(a32 | b32));
        printf("IBIT u32 xor %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", a32, b32, (uint32_t)(a32 ^ b32));

        volatile uint64_t va64 = r1;
        volatile uint64_t vb64 = r2;
        uint64_t a64 = va64, b64 = vb64;
        unsigned sh64 = (unsigned)(r1 & 63u);

        printf("IARITH u64 add %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 + b64));
        printf("IARITH u64 sub %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 - b64));
        printf("IARITH u64 mul %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 * b64));
        if (b64 != 0u) {
            printf("IARITH u64 div %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 / b64));
            printf("IARITH u64 rem %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 % b64));
        }
        printf("ISHIFT u64 shl %" PRIu64 " %u %" PRIu64 "\n", a64, sh64, (uint64_t)(a64 << sh64));
        printf("ISHIFT u64 shr %" PRIu64 " %u %" PRIu64 "\n", a64, sh64, (uint64_t)(a64 >> sh64));
        printf("IBIT u64 and %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 & b64));
        printf("IBIT u64 or %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",  a64, b64, (uint64_t)(a64 | b64));
        printf("IBIT u64 xor %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", a64, b64, (uint64_t)(a64 ^ b64));
    }
}

int main(void) {
    uint16_t probe = UINT16_C(1);
    uint8_t b0 = 0u;
    memcpy(&b0, &probe, sizeof(b0));
    bool is_le = (b0 == 1u);

    printf("ENDIAN %s\n", is_le ? "le" : "be");
    sweep_reinterpret();
    sweep_float_int_casts();
    sweep_pointers();
    sweep_int_casts();
    sweep_unsigned_ops();
    sweep_signed_ops();
    return 0;
}
