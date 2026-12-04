/* Real C99 IEEE-754 ground-truth oracle for Fval_core verification.
   Compiled with both gcc (-frounding-math) and clang under -std=c99 (-O2 and -O0)
   inside framac-analysis:latest. Executes concrete IEEE-754 operations across
   both float (binary32) and double (binary64) on a comprehensive boundary grid
   plus seeded random ULP/subnormal/normal values, strictly excluding C99
   undefined behavior (out-of-range float->int casts). Uses volatile operands
   to prevent compile-time constant folding. Canonicalizes all NaNs to NAN and
   prints exact hex bit patterns (0x%08x for float, 0x%016llx for double) for
   all non-NaN values. */

#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t next_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

static float bits_to_f32(uint32_t b) {
    float x = 0.0f;
    memcpy(&x, &b, sizeof(x));
    return x;
}

static uint32_t f32_to_bits(float x) {
    uint32_t b = 0;
    memcpy(&b, &x, sizeof(b));
    return b;
}

static double bits_to_f64(uint64_t b) {
    double x = 0.0;
    memcpy(&x, &b, sizeof(x));
    return x;
}

static uint64_t f64_to_bits(double x) {
    uint64_t b = 0;
    memcpy(&b, &x, sizeof(b));
    return b;
}

static void fmt_f32(float x, char *buf, size_t n) {
    if (isnan(x)) {
        snprintf(buf, n, "NAN");
    } else {
        uint32_t b = f32_to_bits(x);
        snprintf(buf, n, "0x%08" PRIx32, b);
    }
}

static void fmt_f64(double x, char *buf, size_t n) {
    if (isnan(x)) {
        snprintf(buf, n, "NAN");
    } else {
        uint64_t b = f64_to_bits(x);
        snprintf(buf, n, "0x%016llx", (unsigned long long)b);
    }
}

/* Volatile-guarded float (binary32) operations */
static float f32_neg(float a)   { volatile float va = a; volatile float r = -va; return r; }
static float f32_abs(float a)   { volatile float va = a; volatile float r = fabsf(va); return r; }
static float f32_sqrt(float a)  { volatile float va = a; volatile float r = sqrtf(va); return r; }
static float f32_floor(float a) { volatile float va = a; volatile float r = floorf(va); return r; }
static float f32_ceil(float a)  { volatile float va = a; volatile float r = ceilf(va); return r; }
static float f32_trunc(float a) { volatile float va = a; volatile float r = truncf(va); return r; }
static float f32_round(float a) { volatile float va = a; volatile float r = roundf(va); return r; }

static float f32_add(float a, float b) { volatile float va = a, vb = b; volatile float r = va + vb; return r; }
static float f32_sub(float a, float b) { volatile float va = a, vb = b; volatile float r = va - vb; return r; }
static float f32_mul(float a, float b) { volatile float va = a, vb = b; volatile float r = va * vb; return r; }
static float f32_div(float a, float b) { volatile float va = a, vb = b; volatile float r = va / vb; return r; }

static int f32_lt(float a, float b) { volatile float va = a, vb = b; return (va < vb) ? 1 : 0; }
static int f32_le(float a, float b) { volatile float va = a, vb = b; return (va <= vb) ? 1 : 0; }
static int f32_gt(float a, float b) { volatile float va = a, vb = b; return (va > vb) ? 1 : 0; }
static int f32_ge(float a, float b) { volatile float va = a, vb = b; return (va >= vb) ? 1 : 0; }
static int f32_eq(float a, float b) { volatile float va = a, vb = b; return (va == vb) ? 1 : 0; }
static int f32_ne(float a, float b) { volatile float va = a, vb = b; return (va != vb) ? 1 : 0; }

/* Volatile-guarded double (binary64) operations */
static double f64_neg(double a)   { volatile double va = a; volatile double r = -va; return r; }
static double f64_abs(double a)   { volatile double va = a; volatile double r = fabs(va); return r; }
static double f64_sqrt(double a)  { volatile double va = a; volatile double r = sqrt(va); return r; }
static double f64_floor(double a) { volatile double va = a; volatile double r = floor(va); return r; }
static double f64_ceil(double a)  { volatile double va = a; volatile double r = ceil(va); return r; }
static double f64_trunc(double a) { volatile double va = a; volatile double r = trunc(va); return r; }
static double f64_round(double a) { volatile double va = a; volatile double r = round(va); return r; }

static double f64_add(double a, double b) { volatile double va = a, vb = b; volatile double r = va + vb; return r; }
static double f64_sub(double a, double b) { volatile double va = a, vb = b; volatile double r = va - vb; return r; }
static double f64_mul(double a, double b) { volatile double va = a, vb = b; volatile double r = va * vb; return r; }
static double f64_div(double a, double b) { volatile double va = a, vb = b; volatile double r = va / vb; return r; }

static int f64_lt(double a, double b) { volatile double va = a, vb = b; return (va < vb) ? 1 : 0; }
static int f64_le(double a, double b) { volatile double va = a, vb = b; return (va <= vb) ? 1 : 0; }
static int f64_gt(double a, double b) { volatile double va = a, vb = b; return (va > vb) ? 1 : 0; }
static int f64_ge(double a, double b) { volatile double va = a, vb = b; return (va >= vb) ? 1 : 0; }
static int f64_eq(double a, double b) { volatile double va = a, vb = b; return (va == vb) ? 1 : 0; }
static int f64_ne(double a, double b) { volatile double va = a, vb = b; return (va != vb) ? 1 : 0; }

/* Volatile-guarded float <-> double casts */
static double f32_to_f64(float a)  { volatile float va = a; volatile double r = (double)va; return r; }
static float  f64_to_f32(double a) { volatile double va = a; volatile float r = (float)va; return r; }

/* Generate deterministic random non-NaN binary32 values covering subnormals,
   normal boundaries, ULP neighbors, and general exponents. */
static float random_f32(size_t idx) {
    uint64_t r = next_u64();
    uint32_t sign = (r & 1u) ? UINT32_C(0x80000000) : UINT32_C(0);
    r >>= 1;
    uint32_t exp = 0;
    uint32_t mant = (uint32_t)(r & UINT32_C(0x007fffff));
    r >>= 23;
    switch (idx % 5) {
        case 0: /* subnormal */
            exp = 0u;
            if (mant == 0u) mant = 1u;
            break;
        case 1: /* min normal & neighbors */
            exp = 1u;
            mant &= UINT32_C(0x7);
            break;
        case 2: /* near 1.0 */
            exp = 126u + (uint32_t)(r % 4u);
            break;
        case 3: /* near FLT_MAX */
            exp = 253u + (uint32_t)(r % 2u);
            mant |= UINT32_C(0x007ffff0);
            break;
        default: /* general finite */
            exp = 1u + (uint32_t)(r % 254u);
            break;
    }
    return bits_to_f32(sign | (exp << 23) | mant);
}

/* Generate deterministic random non-NaN binary64 values covering subnormals,
   normal boundaries, ULP neighbors, and general exponents. */
static double random_f64(size_t idx) {
    uint64_t r = next_u64();
    uint64_t sign = (r & 1u) ? UINT64_C(0x8000000000000000) : UINT64_C(0);
    uint64_t mant = next_u64() & UINT64_C(0x000fffffffffffff);
    uint64_t exp = 0;
    r >>= 1;
    switch (idx % 5) {
        case 0: /* subnormal */
            exp = 0u;
            if (mant == 0u) mant = 1u;
            break;
        case 1: /* min normal & neighbors */
            exp = 1u;
            mant &= UINT64_C(0x7);
            break;
        case 2: /* near 1.0 */
            exp = 1022u + (r % 4u);
            break;
        case 3: /* near DBL_MAX */
            exp = 2045u + (r % 2u);
            mant |= UINT64_C(0x000ffffffffffff0);
            break;
        default: /* general finite */
            exp = 1u + (r % 2046u);
            break;
    }
    return bits_to_f64(sign | (exp << 52) | mant);
}

static void emit_f2i_f32(float x) {
    if (!isfinite(x)) return;
    double dx = (double)x;
    double tx = trunc(dx);
    char sx[32];
    fmt_f32(x, sx, sizeof(sx));
    volatile float vx = x;
    if (tx >= -128.0 && tx <= 127.0) {
        volatile int8_t r = (int8_t)vx;
        printf("F2I f32 i8 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx <= 255.0) {
        volatile uint8_t r = (uint8_t)vx;
        printf("F2I f32 u8 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -32768.0 && tx <= 32767.0) {
        volatile int16_t r = (int16_t)vx;
        printf("F2I f32 i16 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx <= 65535.0) {
        volatile uint16_t r = (uint16_t)vx;
        printf("F2I f32 u16 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -2147483648.0 && tx < 2147483648.0) {
        volatile int32_t r = (int32_t)vx;
        printf("F2I f32 i32 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx < 4294967296.0) {
        volatile uint32_t r = (uint32_t)vx;
        printf("F2I f32 u32 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -9223372036854775808.0 && tx < 9223372036854775808.0) {
        volatile int64_t r = (int64_t)vx;
        printf("F2I f32 i64 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx < 18446744073709551616.0) {
        volatile uint64_t r = (uint64_t)vx;
        printf("F2I f32 u64 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
}

static void emit_f2i_f64(double x) {
    if (!isfinite(x)) return;
    double tx = trunc(x);
    char sx[32];
    fmt_f64(x, sx, sizeof(sx));
    volatile double vx = x;
    if (tx >= -128.0 && tx <= 127.0) {
        volatile int8_t r = (int8_t)vx;
        printf("F2I f64 i8 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx <= 255.0) {
        volatile uint8_t r = (uint8_t)vx;
        printf("F2I f64 u8 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -32768.0 && tx <= 32767.0) {
        volatile int16_t r = (int16_t)vx;
        printf("F2I f64 i16 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx <= 65535.0) {
        volatile uint16_t r = (uint16_t)vx;
        printf("F2I f64 u16 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -2147483648.0 && tx < 2147483648.0) {
        volatile int32_t r = (int32_t)vx;
        printf("F2I f64 i32 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx < 4294967296.0) {
        volatile uint32_t r = (uint32_t)vx;
        printf("F2I f64 u32 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
    if (tx >= -9223372036854775808.0 && tx < 9223372036854775808.0) {
        volatile int64_t r = (int64_t)vx;
        printf("F2I f64 i64 %s %" PRId64 "\n", sx, (int64_t)r);
    }
    if (tx >= 0.0 && tx < 18446744073709551616.0) {
        volatile uint64_t r = (uint64_t)vx;
        printf("F2I f64 u64 %s %" PRIu64 "\n", sx, (uint64_t)r);
    }
}

static void sweep_f32(const float *vals, size_t n) {
    char sx[32], sy[32], sr[32];
    for (size_t i = 0; i < n; i++) {
        float x = vals[i];
        fmt_f32(x, sx, sizeof(sx));

        fmt_f32(f32_neg(x), sr, sizeof(sr));   printf("UN f32 neg %s %s\n", sx, sr);
        fmt_f32(f32_abs(x), sr, sizeof(sr));   printf("UN f32 abs %s %s\n", sx, sr);
        fmt_f32(f32_sqrt(x), sr, sizeof(sr));  printf("UN f32 sqrt %s %s\n", sx, sr);
        fmt_f32(f32_floor(x), sr, sizeof(sr)); printf("UN f32 floor %s %s\n", sx, sr);
        fmt_f32(f32_ceil(x), sr, sizeof(sr));  printf("UN f32 ceil %s %s\n", sx, sr);
        fmt_f32(f32_trunc(x), sr, sizeof(sr)); printf("UN f32 trunc %s %s\n", sx, sr);
        fmt_f32(f32_round(x), sr, sizeof(sr)); printf("UN f32 round %s %s\n", sx, sr);

        volatile float vx = x;
        printf("PRED f32 isfinite %s %d\n", sx, isfinite(vx) ? 1 : 0);
        printf("PRED f32 isinf %s %d\n", sx, isinf(vx) ? 1 : 0);
        printf("PRED f32 isnan %s %d\n", sx, isnan(vx) ? 1 : 0);
        if (!isnan(vx)) {
            /* NaN sign bit is implementation-defined in C99 and not tracked by Fval. */
            printf("PRED f32 signbit %s %d\n", sx, signbit(vx) ? 1 : 0);
        }

        fmt_f64(f32_to_f64(x), sr, sizeof(sr));
        printf("FCAST f32 f64 %s %s\n", sx, sr);

        emit_f2i_f32(x);

        for (size_t j = 0; j < n; j++) {
            float y = vals[j];
            fmt_f32(y, sy, sizeof(sy));

            fmt_f32(f32_add(x, y), sr, sizeof(sr)); printf("BIN f32 add %s %s %s\n", sx, sy, sr);
            fmt_f32(f32_sub(x, y), sr, sizeof(sr)); printf("BIN f32 sub %s %s %s\n", sx, sy, sr);
            fmt_f32(f32_mul(x, y), sr, sizeof(sr)); printf("BIN f32 mul %s %s %s\n", sx, sy, sr);
            fmt_f32(f32_div(x, y), sr, sizeof(sr)); printf("BIN f32 div %s %s %s\n", sx, sy, sr);

            printf("CMP f32 lt %s %s %d\n", sx, sy, f32_lt(x, y));
            printf("CMP f32 le %s %s %d\n", sx, sy, f32_le(x, y));
            printf("CMP f32 gt %s %s %d\n", sx, sy, f32_gt(x, y));
            printf("CMP f32 ge %s %s %d\n", sx, sy, f32_ge(x, y));
            printf("CMP f32 eq %s %s %d\n", sx, sy, f32_eq(x, y));
            printf("CMP f32 ne %s %s %d\n", sx, sy, f32_ne(x, y));
        }
    }
}

static void sweep_f64(const double *vals, size_t n) {
    char sx[32], sy[32], sr[32];
    for (size_t i = 0; i < n; i++) {
        double x = vals[i];
        fmt_f64(x, sx, sizeof(sx));

        fmt_f64(f64_neg(x), sr, sizeof(sr));   printf("UN f64 neg %s %s\n", sx, sr);
        fmt_f64(f64_abs(x), sr, sizeof(sr));   printf("UN f64 abs %s %s\n", sx, sr);
        fmt_f64(f64_sqrt(x), sr, sizeof(sr));  printf("UN f64 sqrt %s %s\n", sx, sr);
        fmt_f64(f64_floor(x), sr, sizeof(sr)); printf("UN f64 floor %s %s\n", sx, sr);
        fmt_f64(f64_ceil(x), sr, sizeof(sr));  printf("UN f64 ceil %s %s\n", sx, sr);
        fmt_f64(f64_trunc(x), sr, sizeof(sr)); printf("UN f64 trunc %s %s\n", sx, sr);
        fmt_f64(f64_round(x), sr, sizeof(sr)); printf("UN f64 round %s %s\n", sx, sr);

        volatile double vx = x;
        printf("PRED f64 isfinite %s %d\n", sx, isfinite(vx) ? 1 : 0);
        printf("PRED f64 isinf %s %d\n", sx, isinf(vx) ? 1 : 0);
        printf("PRED f64 isnan %s %d\n", sx, isnan(vx) ? 1 : 0);
        if (!isnan(vx)) {
            printf("PRED f64 signbit %s %d\n", sx, signbit(vx) ? 1 : 0);
        }

        fmt_f32(f64_to_f32(x), sr, sizeof(sr));
        printf("FCAST f64 f32 %s %s\n", sx, sr);

        emit_f2i_f64(x);

        for (size_t j = 0; j < n; j++) {
            double y = vals[j];
            fmt_f64(y, sy, sizeof(sy));

            fmt_f64(f64_add(x, y), sr, sizeof(sr)); printf("BIN f64 add %s %s %s\n", sx, sy, sr);
            fmt_f64(f64_sub(x, y), sr, sizeof(sr)); printf("BIN f64 sub %s %s %s\n", sx, sy, sr);
            fmt_f64(f64_mul(x, y), sr, sizeof(sr)); printf("BIN f64 mul %s %s %s\n", sx, sy, sr);
            fmt_f64(f64_div(x, y), sr, sizeof(sr)); printf("BIN f64 div %s %s %s\n", sx, sy, sr);

            printf("CMP f64 lt %s %s %d\n", sx, sy, f64_lt(x, y));
            printf("CMP f64 le %s %s %d\n", sx, sy, f64_le(x, y));
            printf("CMP f64 gt %s %s %d\n", sx, sy, f64_gt(x, y));
            printf("CMP f64 ge %s %s %d\n", sx, sy, f64_ge(x, y));
            printf("CMP f64 eq %s %s %d\n", sx, sy, f64_eq(x, y));
            printf("CMP f64 ne %s %s %d\n", sx, sy, f64_ne(x, y));
        }
    }
}

static void sweep_extra_casts(void) {
    char sx[32], sr[32];

    /* Critical double -> float narrowing boundaries (overflow, subnormal, tie-to-even) */
    const double d2f_edges[] = {
        -0x1p+128, -0x1.ffffff0000001p+127, -0x1.ffffffp+127, -0x1.fffffep+127,
        -0x1p-126, -0x1.fffffep-127, -0x1.fffffcp-127,
        -0x1p-149, -0x1.0000000000001p-150, -0x1p-150, -0x1p-151,
        0x1p-151, 0x1p-150, 0x1.0000000000001p-150, 0x1p-149,
        0x1.fffffcp-127, 0x1.fffffep-127, 0x1p-126,
        1.0 + 0x1p-24, 1.0 + 0x1p-24 + 0x1p-52, 1.0 + 0x1.8p-23,
        0x1.fffffep+127, 0x1.ffffffp+127, 0x1.ffffff0000001p+127, 0x1p+128
    };
    for (size_t i = 0; i < sizeof(d2f_edges) / sizeof(d2f_edges[0]); i++) {
        double x = d2f_edges[i];
        fmt_f64(x, sx, sizeof(sx));
        fmt_f32(f64_to_f32(x), sr, sizeof(sr));
        printf("FCAST f64 f32 %s %s\n", sx, sr);
    }

    /* Extra float->int boundary points for f32 and f64 */
    const float f32_int_edges[] = {
        -128.999f, -128.0f, -0.999f, -0.5f, 127.0f, 127.999f, 255.0f, 255.999f,
        -32768.0f, 32767.0f, 65535.0f,
        -2147483648.0f, 2147483520.0f, 4294967040.0f,
        -0x1p+63f, 0x1.fffffep+62f, 0x1.fffffep+63f
    };
    for (size_t i = 0; i < sizeof(f32_int_edges) / sizeof(f32_int_edges[0]); i++) {
        emit_f2i_f32(f32_int_edges[i]);
    }

    const double f64_int_edges[] = {
        -128.999, -128.0, -0.999, -0.5, 127.0, 127.999, 255.0, 255.999,
        -32768.999, -32768.0, 32767.0, 32767.999, 65535.0, 65535.999,
        -2147483648.999, -2147483648.0, 2147483647.0, 2147483647.999,
        4294967295.0, 4294967295.999,
        -0x1p+63, 0x1.fffffffffffffp+62, 0x1.fffffffffffffp+63
    };
    for (size_t i = 0; i < sizeof(f64_int_edges) / sizeof(f64_int_edges[0]); i++) {
        emit_f2i_f64(f64_int_edges[i]);
    }

    /* int8_t -> float/double */
    const int8_t i8s[] = { INT8_MIN, INT8_MIN + 1, -1, 0, 1, INT8_MAX - 1, INT8_MAX };
    for (size_t i = 0; i < sizeof(i8s) / sizeof(i8s[0]); i++) {
        volatile int8_t vx = i8s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F i8 f32 %" PRId64 " %s\n", (int64_t)i8s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F i8 f64 %" PRId64 " %s\n", (int64_t)i8s[i], sr);
    }

    /* uint8_t -> float/double */
    const uint8_t u8s[] = { 0u, 1u, 127u, 128u, 254u, 255u };
    for (size_t i = 0; i < sizeof(u8s) / sizeof(u8s[0]); i++) {
        volatile uint8_t vx = u8s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F u8 f32 %" PRIu64 " %s\n", (uint64_t)u8s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F u8 f64 %" PRIu64 " %s\n", (uint64_t)u8s[i], sr);
    }

    /* int16_t -> float/double */
    const int16_t i16s[] = { INT16_MIN, INT16_MIN + 1, -256, -1, 0, 1, 255, INT16_MAX - 1, INT16_MAX };
    for (size_t i = 0; i < sizeof(i16s) / sizeof(i16s[0]); i++) {
        volatile int16_t vx = i16s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F i16 f32 %" PRId64 " %s\n", (int64_t)i16s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F i16 f64 %" PRId64 " %s\n", (int64_t)i16s[i], sr);
    }

    /* uint16_t -> float/double */
    const uint16_t u16s[] = { 0u, 1u, 255u, 32767u, 32768u, 65534u, 65535u };
    for (size_t i = 0; i < sizeof(u16s) / sizeof(u16s[0]); i++) {
        volatile uint16_t vx = u16s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F u16 f32 %" PRIu64 " %s\n", (uint64_t)u16s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F u16 f64 %" PRIu64 " %s\n", (uint64_t)u16s[i], sr);
    }

    /* int32_t -> float/double (including +-2^24 +- 1) */
    const int32_t i32s[] = {
        INT32_MIN, INT32_MIN + 1,
        -16777219, -16777218, -16777217, -16777216, -16777215,
        -1, 0, 1,
        16777215, 16777216, 16777217, 16777218, 16777219,
        INT32_MAX - 1, INT32_MAX
    };
    for (size_t i = 0; i < sizeof(i32s) / sizeof(i32s[0]); i++) {
        volatile int32_t vx = i32s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F i32 f32 %" PRId64 " %s\n", (int64_t)i32s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F i32 f64 %" PRId64 " %s\n", (int64_t)i32s[i], sr);
    }

    /* uint32_t -> float/double */
    const uint32_t u32s[] = {
        0u, 1u, 16777215u, 16777216u, 16777217u, 16777218u, 16777219u,
        2147483647u, 2147483648u, UINT32_MAX - 1u, UINT32_MAX
    };
    for (size_t i = 0; i < sizeof(u32s) / sizeof(u32s[0]); i++) {
        volatile uint32_t vx = u32s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F u32 f32 %" PRIu64 " %s\n", (uint64_t)u32s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F u32 f64 %" PRIu64 " %s\n", (uint64_t)u32s[i], sr);
    }

    /* int64_t -> float/double (including +-2^24+-1, +-2^53+-1, INT64_MIN/MAX + random) */
    int64_t i64s[40] = {
        INT64_MIN, INT64_MIN + 1,
        INT64_C(-9007199254740995), INT64_C(-9007199254740994),
        INT64_C(-9007199254740993), INT64_C(-9007199254740992), INT64_C(-9007199254740991),
        INT64_C(-16777217), INT64_C(-16777216), INT64_C(-16777215),
        INT64_C(-1), INT64_C(0), INT64_C(1),
        INT64_C(16777215), INT64_C(16777216), INT64_C(16777217),
        INT64_C(9007199254740991), INT64_C(9007199254740992),
        INT64_C(9007199254740993), INT64_C(9007199254740994), INT64_C(9007199254740995),
        INT64_MAX - 1, INT64_MAX,
        INT64_C(0)
    };
    for (size_t i = 23; i < 40; i++) {
        i64s[i] = (int64_t)next_u64();
    }
    for (size_t i = 0; i < 40; i++) {
        volatile int64_t vx = i64s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F i64 f32 %" PRId64 " %s\n", i64s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F i64 f64 %" PRId64 " %s\n", i64s[i], sr);
    }

    /* uint64_t -> float/double (including 2^24+-1, 2^53+-1, 2^63+-1, UINT64_MAX + random) */
    uint64_t u64s[32] = {
        UINT64_C(0), UINT64_C(1),
        UINT64_C(16777215), UINT64_C(16777216), UINT64_C(16777217),
        UINT64_C(9007199254740991), UINT64_C(9007199254740992),
        UINT64_C(9007199254740993), UINT64_C(9007199254740994), UINT64_C(9007199254740995),
        UINT64_C(9223372036854775807), UINT64_C(9223372036854775808), UINT64_C(9223372036854775809),
        UINT64_MAX - 1u, UINT64_MAX,
        UINT64_C(0)
    };
    for (size_t i = 15; i < 32; i++) {
        u64s[i] = next_u64();
    }
    for (size_t i = 0; i < 32; i++) {
        volatile uint64_t vx = u64s[i];
        volatile float rf = (float)vx;
        volatile double rd = (double)vx;
        fmt_f32(rf, sr, sizeof(sr)); printf("I2F u64 f32 %" PRIu64 " %s\n", u64s[i], sr);
        fmt_f64(rd, sr, sizeof(sr)); printf("I2F u64 f64 %" PRIu64 " %s\n", u64s[i], sr);
    }
}

int main(void) {
    /* 27 canonical boundary values + 13 seeded random ULP/subnormal/normal values = 40 */
    float f32_vals[40] = {
        bits_to_f32(UINT32_C(0xff800000)), /* -inf */
        bits_to_f32(UINT32_C(0xff7fffff)), /* -FLT_MAX */
        -16777216.0f,
        -129.5f,
        -2.5f,
        -1.5f,
        -1.0f,
        -0.5f,
        bits_to_f32(UINT32_C(0x80800000)), /* -min_norm */
        bits_to_f32(UINT32_C(0x807fffff)), /* -max_sub */
        bits_to_f32(UINT32_C(0x80000001)), /* -min_sub */
        bits_to_f32(UINT32_C(0x80000000)), /* -0.0 */
        bits_to_f32(UINT32_C(0x00000000)), /* +0.0 */
        bits_to_f32(UINT32_C(0x00000001)), /* +min_sub */
        bits_to_f32(UINT32_C(0x007fffff)), /* +max_sub */
        bits_to_f32(UINT32_C(0x00800000)), /* +min_norm */
        0.25f,
        0.5f,
        1.0f,
        1.5f,
        2.5f,
        127.5f,
        16777215.0f,
        16777216.0f,
        bits_to_f32(UINT32_C(0x7f7fffff)), /* +FLT_MAX */
        bits_to_f32(UINT32_C(0x7f800000)), /* +inf */
        bits_to_f32(UINT32_C(0x7fc00000)), /* NaN */
        0.0f
    };
    for (size_t i = 27; i < 40; i++) {
        f32_vals[i] = random_f32(i - 27);
    }
    sweep_f32(f32_vals, 40);

    double f64_vals[40] = {
        bits_to_f64(UINT64_C(0xfff0000000000000)), /* -inf */
        bits_to_f64(UINT64_C(0xffefffffffffffff)), /* -DBL_MAX */
        -16777216.0,
        -129.5,
        -2.5,
        -1.5,
        -1.0,
        -0.5,
        bits_to_f64(UINT64_C(0x8010000000000000)), /* -min_norm */
        bits_to_f64(UINT64_C(0x800fffffffffffff)), /* -max_sub */
        bits_to_f64(UINT64_C(0x8000000000000001)), /* -min_sub */
        bits_to_f64(UINT64_C(0x8000000000000000)), /* -0.0 */
        bits_to_f64(UINT64_C(0x0000000000000000)), /* +0.0 */
        bits_to_f64(UINT64_C(0x0000000000000001)), /* +min_sub */
        bits_to_f64(UINT64_C(0x000fffffffffffff)), /* +max_sub */
        bits_to_f64(UINT64_C(0x0010000000000000)), /* +min_norm */
        0.25,
        0.5,
        1.0,
        1.5,
        2.5,
        127.5,
        16777215.0,
        16777216.0,
        bits_to_f64(UINT64_C(0x7fefffffffffffff)), /* +DBL_MAX */
        bits_to_f64(UINT64_C(0x7ff0000000000000)), /* +inf */
        bits_to_f64(UINT64_C(0x7ff8000000000000)), /* NaN */
        0.0
    };
    for (size_t i = 27; i < 40; i++) {
        f64_vals[i] = random_f64(i - 27);
    }
    sweep_f64(f64_vals, 40);

    sweep_extra_casts();
    return 0;
}
