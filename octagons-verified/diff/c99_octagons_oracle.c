/* Real C99 concrete ground-truth oracle for Octagons_core verification.
   Compiled 4 ways with gcc and clang under -std=c99 -Wall -Wextra -Werror
   (-O2 and -O0) inside framac-analysis:latest, verified 4-way bit-exact via cmp.

   Strictly conforming, zero-UB C99 (no <math.h> / -lm, no compiler extensions)
   executing relational integer (i8, u8, i16, u16, i32, u32, i64, u64) and
   IEEE-754 floating-point (f32, f64) concrete state sequences:
     1. Assignments:
          IASSIGN_CONST       <ty> <x0> <c> <x_math> <x_wrap> <ovf>
          IASSIGN_COPY_OFF    <ty> <neg_y> <x0> <y0> <c> <x_math> <x_wrap> <ovf> <xpy_math> <xmy_math>
          IASSIGN_SELF_SHIFT  <ty> <neg_x> <x0> <y0> <c> <x_math> <x_wrap> <ovf> <pre_xpy> <pre_xmy> <post_xpy> <post_xmy>
          IASSIGN_CAST        <src_ty> <dst_ty> <y0> <c> <math_val> <dst_wrap> <ovf>
     2. Transitive chains ((x, y) + (y, z) -> (x, z), all 4 sign combos pp/pm/mp/mm):
          ITRANS              <ty> <sign> <x> <y> <z> <xy_math> <yz_math> <xz_derived> <xz_other> <xy_ovf> <yz_ovf> <xz_ovf>
          FTRANS              <fty> <sign> <x> <y> <z> <xy> <yz> <xz_add> <xz_sub> <derived_eq>
     3. Branch guards (x +- y cmp c for cmp in lt/le/gt/ge/eq/ne, taken & not-taken):
          IGUARD              <ty> <arith> <cmp> <x> <y> <c> <lhs_math> <lhs_wrap> <ovf> <truth_math> <truth_wrap>
          FGUARD              <fty> <arith> <cmp> <x> <y> <c> <lhs> <truth>
     4. Float edge cases (-0.0, +0.0, subnormals, large values, +-inf, NaN, exact vs rounded):
          FEDGE               <fty> <tag> <x> <y> <x_cls> <y_cls> <neg_x> <x_plus_y> <x_minus_y> <y_minus_x> <rt_sub> <exact_rt>
     5. Join/merge diamond patterns (two branches updating (x, y) differently, infer_intervals):
          IJOIN               <ty> <pat> <x0> <y0> <xl> <yl> <xr> <yr> <x_lo> <x_hi> <y_lo> <y_hi> <xpy_lo> <xpy_hi> <xmy_lo> <xmy_hi> <ovf_any>
          FJOIN               <fty> <pat> <x0> <y0> <xl> <yl> <xr> <yr> <xl_p_yl> <xl_m_yl> <xr_p_yr> <xr_m_yr>

   Fields are tab-separated ('\t'). Integer values are exact base-10 decimals.
   IEEE-754 float/double values are exact hex bit patterns (0x%08x / 0x%016llx)
   with all NaNs canonicalized to NAN so 4-way cmp is bit-exact. */

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* =========================================================================
 * Deterministic xorshift64* PRNG
 * ========================================================================= */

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
 * Pure C99 exact 128-bit signed integer arithmetic (zero UB, no __int128)
 * Value represented is hi * 2^64 + lo.
 * ========================================================================= */

typedef struct {
    int64_t  hi;
    uint64_t lo;
} i128_t;

static i128_t i128_from_i64(int64_t v) {
    i128_t r;
    r.hi = (v < 0) ? -1 : 0;
    r.lo = (uint64_t)v;
    return r;
}

static i128_t i128_from_u64(uint64_t v) {
    i128_t r;
    r.hi = 0;
    r.lo = v;
    return r;
}

static i128_t i128_neg(i128_t a) {
    i128_t r;
    if (a.lo == 0u) {
        r.hi = -a.hi;
        r.lo = 0u;
    } else {
        r.hi = -a.hi - 1;
        r.lo = UINT64_C(0) - a.lo;
    }
    return r;
}

static i128_t i128_add(i128_t a, i128_t b) {
    uint64_t lo = a.lo + b.lo;
    int64_t carry = (lo < a.lo) ? 1 : 0;
    i128_t r;
    r.hi = a.hi + b.hi + carry;
    r.lo = lo;
    return r;
}

static i128_t i128_sub(i128_t a, i128_t b) {
    return i128_add(a, i128_neg(b));
}

static int i128_cmp(i128_t a, i128_t b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static i128_t i128_min(i128_t a, i128_t b) {
    return (i128_cmp(a, b) <= 0) ? a : b;
}

static i128_t i128_max(i128_t a, i128_t b) {
    return (i128_cmp(a, b) >= 0) ? a : b;
}

static void fmt_i128(i128_t v, char *buf, size_t n) {
    char tmp[64];
    size_t len = 0u;
    bool neg = false;

    if (v.hi == 0 && v.lo == 0u) {
        snprintf(buf, n, "0");
        return;
    }
    if (v.hi < 0) {
        neg = true;
        v = i128_neg(v);
    }

    uint64_t hi = (uint64_t)v.hi;
    uint64_t lo = v.lo;
    uint32_t limbs[4];
    limbs[0] = (uint32_t)(hi >> 32);
    limbs[1] = (uint32_t)(hi & UINT64_C(0xffffffff));
    limbs[2] = (uint32_t)(lo >> 32);
    limbs[3] = (uint32_t)(lo & UINT64_C(0xffffffff));

    while (limbs[0] != 0u || limbs[1] != 0u || limbs[2] != 0u || limbs[3] != 0u) {
        uint64_t rem = 0u;
        for (size_t k = 0u; k < 4u; k++) {
            uint64_t cur = (rem << 32) | (uint64_t)limbs[k];
            limbs[k] = (uint32_t)(cur / UINT64_C(10));
            rem = cur % UINT64_C(10);
        }
        tmp[len++] = (char)('0' + (int)rem);
    }

    size_t pos = 0u;
    if (neg && pos + 1u < n) {
        buf[pos++] = '-';
    }
    while (len > 0u && pos + 1u < n) {
        buf[pos++] = tmp[--len];
    }
    buf[pos] = '\0';
}

/* =========================================================================
 * Fixed-width integer type descriptors and UB-free modular wrapping
 * ========================================================================= */

typedef enum {
    ITY_I8 = 0,
    ITY_U8,
    ITY_I16,
    ITY_U16,
    ITY_I32,
    ITY_U32,
    ITY_I64,
    ITY_U64,
    ITY_COUNT
} int_ty_t;

typedef struct {
    const char *name;
    unsigned    bits;
    bool        is_signed;
    uint64_t    mask;
    uint64_t    sign_bit;
    i128_t      min_val;
    i128_t      max_val;
} int_ty_info_t;

static int_ty_info_t get_ity_info(int_ty_t ty) {
    int_ty_info_t info;
    switch (ty) {
        case ITY_I8:
            info.name = "i8"; info.bits = 8u; info.is_signed = true;
            info.mask = UINT64_C(0xff); info.sign_bit = UINT64_C(0x80);
            info.min_val = i128_from_i64(-128); info.max_val = i128_from_i64(127);
            break;
        case ITY_U8:
            info.name = "u8"; info.bits = 8u; info.is_signed = false;
            info.mask = UINT64_C(0xff); info.sign_bit = 0u;
            info.min_val = i128_from_u64(0u); info.max_val = i128_from_u64(255u);
            break;
        case ITY_I16:
            info.name = "i16"; info.bits = 16u; info.is_signed = true;
            info.mask = UINT64_C(0xffff); info.sign_bit = UINT64_C(0x8000);
            info.min_val = i128_from_i64(-32768); info.max_val = i128_from_i64(32767);
            break;
        case ITY_U16:
            info.name = "u16"; info.bits = 16u; info.is_signed = false;
            info.mask = UINT64_C(0xffff); info.sign_bit = 0u;
            info.min_val = i128_from_u64(0u); info.max_val = i128_from_u64(65535u);
            break;
        case ITY_I32:
            info.name = "i32"; info.bits = 32u; info.is_signed = true;
            info.mask = UINT64_C(0xffffffff); info.sign_bit = UINT64_C(0x80000000);
            info.min_val = i128_from_i64(INT32_MIN); info.max_val = i128_from_i64(INT32_MAX);
            break;
        case ITY_U32:
            info.name = "u32"; info.bits = 32u; info.is_signed = false;
            info.mask = UINT64_C(0xffffffff); info.sign_bit = 0u;
            info.min_val = i128_from_u64(0u); info.max_val = i128_from_u64(UINT32_MAX);
            break;
        case ITY_I64:
            info.name = "i64"; info.bits = 64u; info.is_signed = true;
            info.mask = UINT64_MAX; info.sign_bit = UINT64_C(0x8000000000000000);
            info.min_val = i128_from_i64(INT64_MIN); info.max_val = i128_from_i64(INT64_MAX);
            break;
        case ITY_U64:
        default:
            info.name = "u64"; info.bits = 64u; info.is_signed = false;
            info.mask = UINT64_MAX; info.sign_bit = 0u;
            info.min_val = i128_from_u64(0u); info.max_val = i128_from_u64(UINT64_MAX);
            break;
    }
    return info;
}

static bool i128_in_ty(i128_t v, const int_ty_info_t *info) {
    return i128_cmp(v, info->min_val) >= 0 && i128_cmp(v, info->max_val) <= 0;
}

/* Convert an exact i128_t to its two's-complement / modular representation
   in the target integer type, returning the exact wrapped value as i128_t. */
static i128_t wrap_to_ty(i128_t v, const int_ty_info_t *info) {
    uint64_t u = v.lo & info->mask;
    if (!info->is_signed) {
        return i128_from_u64(u);
    }
    if ((u & info->sign_bit) == 0u) {
        return i128_from_u64(u);
    }
    /* Negative in two's complement: value = -( (~u & mask) + 1 ) */
    uint64_t mag = ((~u) & info->mask) + UINT64_C(1);
    return i128_neg(i128_from_u64(mag));
}

/* Volatile-guarded concrete C99 execution check for non-overflowing signed
   or any unsigned value, ensuring actual C99 runtime execution without UB. */
static i128_t concrete_touch_ty(i128_t wrapped, const int_ty_info_t *info) {
    uint64_t u = wrapped.lo & info->mask;
    switch (info->bits) {
        case 8u:
            if (!info->is_signed) {
                volatile uint8_t v = (uint8_t)u;
                return i128_from_u64((uint64_t)v);
            } else {
                int64_t s = (wrapped.hi < 0)
                    ? -(int64_t)(UINT64_C(0) - wrapped.lo)
                    : (int64_t)wrapped.lo;
                volatile int8_t v = (int8_t)s;
                return i128_from_i64((int64_t)v);
            }
        case 16u:
            if (!info->is_signed) {
                volatile uint16_t v = (uint16_t)u;
                return i128_from_u64((uint64_t)v);
            } else {
                int64_t s = (wrapped.hi < 0)
                    ? -(int64_t)(UINT64_C(0) - wrapped.lo)
                    : (int64_t)wrapped.lo;
                volatile int16_t v = (int16_t)s;
                return i128_from_i64((int64_t)v);
            }
        case 32u:
            if (!info->is_signed) {
                volatile uint32_t v = (uint32_t)u;
                return i128_from_u64((uint64_t)v);
            } else {
                int64_t s = (wrapped.hi < 0)
                    ? -(int64_t)(UINT64_C(0) - wrapped.lo)
                    : (int64_t)wrapped.lo;
                volatile int32_t v = (int32_t)s;
                return i128_from_i64((int64_t)v);
            }
        case 64u:
        default:
            if (!info->is_signed) {
                volatile uint64_t v = u;
                return i128_from_u64(v);
            } else {
                int64_t s;
                if (wrapped.hi < 0 && wrapped.lo == UINT64_C(0x8000000000000000)) {
                    s = INT64_MIN;
                } else if (wrapped.hi < 0) {
                    s = -(int64_t)(UINT64_C(0) - wrapped.lo);
                } else {
                    s = (int64_t)wrapped.lo;
                }
                volatile int64_t v = s;
                return i128_from_i64(v);
            }
    }
}

typedef enum {
    CMP_LT = 0,
    CMP_LE,
    CMP_GT,
    CMP_GE,
    CMP_EQ,
    CMP_NE,
    CMP_COUNT
} cmp_op_t;

static const char *cmp_name(cmp_op_t op) {
    switch (op) {
        case CMP_LT: return "lt";
        case CMP_LE: return "le";
        case CMP_GT: return "gt";
        case CMP_GE: return "ge";
        case CMP_EQ: return "eq";
        case CMP_NE: return "ne";
        default:     return "eq";
    }
}

static int eval_i128_cmp(cmp_op_t op, i128_t a, i128_t b) {
    int c = i128_cmp(a, b);
    switch (op) {
        case CMP_LT: return (c < 0) ? 1 : 0;
        case CMP_LE: return (c <= 0) ? 1 : 0;
        case CMP_GT: return (c > 0) ? 1 : 0;
        case CMP_GE: return (c >= 0) ? 1 : 0;
        case CMP_EQ: return (c == 0) ? 1 : 0;
        case CMP_NE: return (c != 0) ? 1 : 0;
        default:     return 0;
    }
}

/* =========================================================================
 * IEEE-754 float / double helpers (no <math.h> / -lm required)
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

static bool f32_bits_is_nan(uint32_t b) {
    return ((b & UINT32_C(0x7f800000)) == UINT32_C(0x7f800000)) &&
           ((b & UINT32_C(0x007fffff)) != 0u);
}

static bool f64_bits_is_nan(uint64_t b) {
    return ((b & UINT64_C(0x7ff0000000000000)) == UINT64_C(0x7ff0000000000000)) &&
           ((b & UINT64_C(0x000fffffffffffff)) != 0u);
}

static const char *f32_bits_class(uint32_t b) {
    uint32_t exp  = (b >> 23) & UINT32_C(0xff);
    uint32_t mant = b & UINT32_C(0x007fffff);
    if (exp == UINT32_C(0xff)) return (mant == 0u) ? "inf" : "nan";
    if (exp == 0u) return (mant == 0u) ? "zero" : "subnormal";
    return "normal";
}

static const char *f64_bits_class(uint64_t b) {
    uint64_t exp  = (b >> 52) & UINT64_C(0x7ff);
    uint64_t mant = b & UINT64_C(0x000fffffffffffff);
    if (exp == UINT64_C(0x7ff)) return (mant == 0u) ? "inf" : "nan";
    if (exp == 0u) return (mant == 0u) ? "zero" : "subnormal";
    return "normal";
}

static void fmt_f32(float x, char *buf, size_t n) {
    uint32_t b = f32_to_bits(x);
    if (f32_bits_is_nan(b)) {
        snprintf(buf, n, "NAN");
    } else {
        snprintf(buf, n, "0x%08" PRIx32, b);
    }
}

static void fmt_f64(double x, char *buf, size_t n) {
    uint64_t b = f64_to_bits(x);
    if (f64_bits_is_nan(b)) {
        snprintf(buf, n, "NAN");
    } else {
        snprintf(buf, n, "0x%016llx", (unsigned long long)b);
    }
}

/* Volatile-guarded float / double operations to prevent constant folding */
static float f32_neg(float a) { volatile float va = a; volatile float r = -va; return r; }
static float f32_add(float a, float b) { volatile float va = a, vb = b; volatile float r = va + vb; return r; }
static float f32_sub(float a, float b) { volatile float va = a, vb = b; volatile float r = va - vb; return r; }

static double f64_neg(double a) { volatile double va = a; volatile double r = -va; return r; }
static double f64_add(double a, double b) { volatile double va = a, vb = b; volatile double r = va + vb; return r; }
static double f64_sub(double a, double b) { volatile double va = a, vb = b; volatile double r = va - vb; return r; }

static int eval_f32_cmp(cmp_op_t op, float a, float b) {
    volatile float va = a, vb = b;
    switch (op) {
        case CMP_LT: return (va <  vb) ? 1 : 0;
        case CMP_LE: return (va <= vb) ? 1 : 0;
        case CMP_GT: return (va >  vb) ? 1 : 0;
        case CMP_GE: return (va >= vb) ? 1 : 0;
        case CMP_EQ: return (va == vb) ? 1 : 0;
        case CMP_NE: return (va != vb) ? 1 : 0;
        default:     return 0;
    }
}

static int eval_f64_cmp(cmp_op_t op, double a, double b) {
    volatile double va = a, vb = b;
    switch (op) {
        case CMP_LT: return (va <  vb) ? 1 : 0;
        case CMP_LE: return (va <= vb) ? 1 : 0;
        case CMP_GT: return (va >  vb) ? 1 : 0;
        case CMP_GE: return (va >= vb) ? 1 : 0;
        case CMP_EQ: return (va == vb) ? 1 : 0;
        case CMP_NE: return (va != vb) ? 1 : 0;
        default:     return 0;
    }
}

/* =========================================================================
 * Deterministic Value Pools (Integer & Float)
 * ========================================================================= */

static size_t build_int_pool(const int_ty_info_t *info, i128_t *out, size_t max_n) {
    size_t n = 0u;
    i128_t lo = info->min_val;
    i128_t hi = info->max_val;
    i128_t one = i128_from_i64(1);
    i128_t two = i128_from_i64(2);

    /* Core boundary values */
    i128_t candidates[20];
    size_t nc = 0u;
    candidates[nc++] = lo;
    candidates[nc++] = i128_add(lo, one);
    candidates[nc++] = i128_add(lo, two);
    candidates[nc++] = hi;
    candidates[nc++] = i128_sub(hi, one);
    candidates[nc++] = i128_sub(hi, two);
    candidates[nc++] = i128_from_i64(0);
    candidates[nc++] = i128_from_i64(1);
    candidates[nc++] = i128_from_i64(2);
    candidates[nc++] = i128_from_i64(7);
    candidates[nc++] = i128_from_i64(16);
    candidates[nc++] = i128_from_i64(64);
    if (info->is_signed) {
        candidates[nc++] = i128_from_i64(-1);
        candidates[nc++] = i128_from_i64(-2);
        candidates[nc++] = i128_from_i64(-7);
        candidates[nc++] = i128_from_i64(-16);
        candidates[nc++] = i128_from_i64(-64);
    } else {
        /* Half-range boundary for unsigned types */
        uint64_t mid = (info->mask >> 1);
        candidates[nc++] = i128_from_u64(mid);
        candidates[nc++] = i128_from_u64(mid + UINT64_C(1));
    }

    for (size_t i = 0u; i < nc && n < max_n; i++) {
        if (i128_in_ty(candidates[i], info)) {
            out[n++] = concrete_touch_ty(candidates[i], info);
        }
    }
    return n;
}

static i128_t random_int_in_ty(const int_ty_info_t *info, size_t idx) {
    uint64_t r = next_u64();
    if (idx % 4u == 0u) {
        /* Small values near zero (or low range for unsigned) */
        if (info->is_signed) {
            int64_t s = (int64_t)(r % UINT64_C(129)) - 64;
            return concrete_touch_ty(wrap_to_ty(i128_from_i64(s), info), info);
        } else {
            uint64_t u = r % UINT64_C(128);
            return concrete_touch_ty(wrap_to_ty(i128_from_u64(u), info), info);
        }
    }
    i128_t raw = i128_from_u64(r & info->mask);
    return concrete_touch_ty(wrap_to_ty(raw, info), info);
}

static const uint32_t F32_EDGE_BITS[] = {
    UINT32_C(0x00000000), /* +0.0 */
    UINT32_C(0x80000000), /* -0.0 */
    UINT32_C(0x00000001), /* +min_subnormal */
    UINT32_C(0x80000001), /* -min_subnormal */
    UINT32_C(0x007fffff), /* +max_subnormal */
    UINT32_C(0x807fffff), /* -max_subnormal */
    UINT32_C(0x00800000), /* +min_normal */
    UINT32_C(0x80800000), /* -min_normal */
    UINT32_C(0x3f000000), /* +0.5 */
    UINT32_C(0xbf000000), /* -0.5 */
    UINT32_C(0x3f7fffff), /* 1.0 - ulp/2 */
    UINT32_C(0x3f800000), /* +1.0 */
    UINT32_C(0x3f800001), /* 1.0 + ulp */
    UINT32_C(0xbf800000), /* -1.0 */
    UINT32_C(0x40000000), /* +2.0 */
    UINT32_C(0xc0000000), /* -2.0 */
    UINT32_C(0x4b800000), /* +2^24 (exact int boundary) */
    UINT32_C(0x4b800001), /* +2^24 + 2 */
    UINT32_C(0xcb800000), /* -2^24 */
    UINT32_C(0x7effffff), /* ~FLT_MAX / 2 */
    UINT32_C(0x7f7fffff), /* +FLT_MAX */
    UINT32_C(0xff7fffff), /* -FLT_MAX */
    UINT32_C(0x7f800000), /* +inf */
    UINT32_C(0xff800000), /* -inf */
    UINT32_C(0x7fc00000)  /* qNaN */
};

static const uint64_t F64_EDGE_BITS[] = {
    UINT64_C(0x0000000000000000), /* +0.0 */
    UINT64_C(0x8000000000000000), /* -0.0 */
    UINT64_C(0x0000000000000001), /* +min_subnormal */
    UINT64_C(0x8000000000000001), /* -min_subnormal */
    UINT64_C(0x000fffffffffffff), /* +max_subnormal */
    UINT64_C(0x800fffffffffffff), /* -max_subnormal */
    UINT64_C(0x0010000000000000), /* +min_normal */
    UINT64_C(0x8010000000000000), /* -min_normal */
    UINT64_C(0x3fe0000000000000), /* +0.5 */
    UINT64_C(0xbfe0000000000000), /* -0.5 */
    UINT64_C(0x3fefffffffffffff), /* 1.0 - ulp/2 */
    UINT64_C(0x3ff0000000000000), /* +1.0 */
    UINT64_C(0x3ff0000000000001), /* 1.0 + ulp */
    UINT64_C(0xbff0000000000000), /* -1.0 */
    UINT64_C(0x4000000000000000), /* +2.0 */
    UINT64_C(0xc000000000000000), /* -2.0 */
    UINT64_C(0x4340000000000000), /* +2^53 (exact int boundary) */
    UINT64_C(0x4340000000000001), /* +2^53 + 2 */
    UINT64_C(0xc340000000000000), /* -2^53 */
    UINT64_C(0x7fdfffffffffffff), /* ~DBL_MAX / 2 */
    UINT64_C(0x7fefffffffffffff), /* +DBL_MAX */
    UINT64_C(0xffefffffffffffff), /* -DBL_MAX */
    UINT64_C(0x7ff0000000000000), /* +inf */
    UINT64_C(0xfff0000000000000), /* -inf */
    UINT64_C(0x7ff8000000000000)  /* qNaN */
};

static float random_finite_f32(size_t idx) {
    uint64_t r = next_u64();
    uint32_t sign = (r & 1u) ? UINT32_C(0x80000000) : UINT32_C(0);
    r >>= 1;
    uint32_t mant = (uint32_t)(r & UINT32_C(0x007fffff));
    r >>= 23;
    uint32_t exp = 0u;
    switch (idx % 5u) {
        case 0u: exp = 0u; if (mant == 0u) mant = 1u; break; /* subnormal */
        case 1u: exp = 1u; mant &= UINT32_C(0x7); break;     /* min normal */
        case 2u: exp = 125u + (uint32_t)(r % 6u); break;     /* near 1.0 */
        case 3u: exp = 150u + (uint32_t)(r % 4u); break;     /* near 2^24 */
        default: exp = 1u + (uint32_t)(r % 253u); break;     /* general finite */
    }
    return bits_to_f32(sign | (exp << 23) | mant);
}

static double random_finite_f64(size_t idx) {
    uint64_t r = next_u64();
    uint64_t sign = (r & 1u) ? UINT64_C(0x8000000000000000) : UINT64_C(0);
    r >>= 1;
    uint64_t mant = r & UINT64_C(0x000fffffffffffff);
    uint64_t r2 = next_u64();
    uint64_t exp = 0u;
    switch (idx % 5u) {
        case 0u: exp = 0u; if (mant == 0u) mant = 1u; break;  /* subnormal */
        case 1u: exp = 1u; mant &= UINT64_C(0x7); break;      /* min normal */
        case 2u: exp = 1021u + (r2 % UINT64_C(6)); break;     /* near 1.0 */
        case 3u: exp = 1074u + (r2 % UINT64_C(4)); break;     /* near 2^53 */
        default: exp = 1u + (r2 % UINT64_C(2045)); break;     /* general finite */
    }
    return bits_to_f64(sign | (exp << 52) | mant);
}

/* =========================================================================
 * Category 1: Relational Integer Assignments & Narrowing/Wraparound Casts
 * ========================================================================= */

static void emit_iassign_const(const int_ty_info_t *info, i128_t x0, i128_t c) {
    i128_t x_wrap = concrete_touch_ty(wrap_to_ty(c, info), info);
    int ovf = i128_in_ty(c, info) ? 0 : 1;
    char bx0[48], bc[48], bm[48], bw[48];
    fmt_i128(x0, bx0, sizeof(bx0));
    fmt_i128(c, bc, sizeof(bc));
    fmt_i128(c, bm, sizeof(bm));
    fmt_i128(x_wrap, bw, sizeof(bw));
    printf("IASSIGN_CONST\t%s\t%s\t%s\t%s\t%s\t%d\n",
           info->name, bx0, bc, bm, bw, ovf);
}

static void emit_iassign_copy_off(const int_ty_info_t *info, int neg_y,
                                  i128_t x0, i128_t y0, i128_t c) {
    i128_t term = neg_y ? i128_neg(y0) : y0;
    i128_t x_math = i128_add(term, c);
    i128_t x_wrap = concrete_touch_ty(wrap_to_ty(x_math, info), info);
    int ovf = i128_in_ty(x_math, info) ? 0 : 1;
    i128_t xpy = i128_add(x_wrap, y0);
    i128_t xmy = i128_sub(x_wrap, y0);
    char bx0[48], by0[48], bc[48], bm[48], bw[48], bxpy[48], bxmy[48];
    fmt_i128(x0, bx0, sizeof(bx0));
    fmt_i128(y0, by0, sizeof(by0));
    fmt_i128(c, bc, sizeof(bc));
    fmt_i128(x_math, bm, sizeof(bm));
    fmt_i128(x_wrap, bw, sizeof(bw));
    fmt_i128(xpy, bxpy, sizeof(bxpy));
    fmt_i128(xmy, bxmy, sizeof(bxmy));
    printf("IASSIGN_COPY_OFF\t%s\t%d\t%s\t%s\t%s\t%s\t%s\t%d\t%s\t%s\n",
           info->name, neg_y, bx0, by0, bc, bm, bw, ovf, bxpy, bxmy);
}

static void emit_iassign_self_shift(const int_ty_info_t *info, int neg_x,
                                    i128_t x0, i128_t y0, i128_t c) {
    i128_t pre_xpy = i128_add(x0, y0);
    i128_t pre_xmy = i128_sub(x0, y0);
    i128_t term = neg_x ? i128_neg(x0) : x0;
    i128_t x_math = i128_add(term, c);
    i128_t x_wrap = concrete_touch_ty(wrap_to_ty(x_math, info), info);
    int ovf = i128_in_ty(x_math, info) ? 0 : 1;
    i128_t post_xpy = i128_add(x_wrap, y0);
    i128_t post_xmy = i128_sub(x_wrap, y0);

    char bx0[48], by0[48], bc[48], bm[48], bw[48];
    char bpre_p[48], bpre_m[48], bpost_p[48], bpost_m[48];
    fmt_i128(x0, bx0, sizeof(bx0));
    fmt_i128(y0, by0, sizeof(by0));
    fmt_i128(c, bc, sizeof(bc));
    fmt_i128(x_math, bm, sizeof(bm));
    fmt_i128(x_wrap, bw, sizeof(bw));
    fmt_i128(pre_xpy, bpre_p, sizeof(bpre_p));
    fmt_i128(pre_xmy, bpre_m, sizeof(bpre_m));
    fmt_i128(post_xpy, bpost_p, sizeof(bpost_p));
    fmt_i128(post_xmy, bpost_m, sizeof(bpost_m));
    printf("IASSIGN_SELF_SHIFT\t%s\t%d\t%s\t%s\t%s\t%s\t%s\t%d\t%s\t%s\t%s\t%s\n",
           info->name, neg_x, bx0, by0, bc, bm, bw, ovf,
           bpre_p, bpre_m, bpost_p, bpost_m);
}

static void emit_iassign_cast(const int_ty_info_t *src, const int_ty_info_t *dst,
                              i128_t y0, i128_t c) {
    i128_t math_val = i128_add(y0, c);
    i128_t dst_wrap = concrete_touch_ty(wrap_to_ty(math_val, dst), dst);
    int ovf = i128_in_ty(math_val, dst) ? 0 : 1;
    char by0[48], bc[48], bm[48], bw[48];
    fmt_i128(y0, by0, sizeof(by0));
    fmt_i128(c, bc, sizeof(bc));
    fmt_i128(math_val, bm, sizeof(bm));
    fmt_i128(dst_wrap, bw, sizeof(bw));
    printf("IASSIGN_CAST\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           src->name, dst->name, by0, bc, bm, bw, ovf);
}

static void run_category1_int_assignments(void) {
    static const int64_t OFFSETS[] = {
        -128, -17, -2, -1, 0, 1, 2, 17, 127, 256
    };
    const size_t n_off = sizeof(OFFSETS) / sizeof(OFFSETS[0]);

    for (int t = 0; t < ITY_COUNT; t++) {
        int_ty_info_t info = get_ity_info((int_ty_t)t);
        i128_t pool[24];
        size_t np = build_int_pool(&info, pool, 24u);

        /* 1a. IASSIGN_CONST: in-range + out-of-range constants */
        for (size_t i = 0u; i < np; i++) {
            emit_iassign_const(&info, pool[i], pool[(i * 3u + 1u) % np]);
            emit_iassign_const(&info, pool[i], i128_add(info.max_val, i128_from_i64(1)));
            emit_iassign_const(&info, pool[i], i128_sub(info.min_val, i128_from_i64(1)));
        }
        for (size_t k = 0u; k < 30u; k++) {
            i128_t x0 = random_int_in_ty(&info, k);
            i128_t c  = random_int_in_ty(&info, k + 1u);
            emit_iassign_const(&info, x0, c);
        }

        /* 1b. IASSIGN_COPY_OFF: x = y + c and x = -y + c */
        for (size_t i = 0u; i < np; i++) {
            for (size_t j = 0u; j < n_off; j++) {
                i128_t x0 = pool[(i + j) % np];
                i128_t y0 = pool[i];
                i128_t c  = i128_from_i64(OFFSETS[j]);
                emit_iassign_copy_off(&info, 0, x0, y0, c);
                emit_iassign_copy_off(&info, 1, x0, y0, c);
            }
        }
        for (size_t k = 0u; k < 80u; k++) {
            i128_t x0 = random_int_in_ty(&info, k);
            i128_t y0 = random_int_in_ty(&info, k + 2u);
            i128_t c  = random_int_in_ty(&info, k + 5u);
            emit_iassign_copy_off(&info, 0, x0, y0, c);
            emit_iassign_copy_off(&info, 1, x0, y0, c);
        }

        /* 1c. IASSIGN_SELF_SHIFT: x = x + c and x = -x + c */
        for (size_t i = 0u; i < np; i++) {
            for (size_t j = 0u; j < n_off; j++) {
                i128_t x0 = pool[i];
                i128_t y0 = pool[(i * 5u + j) % np];
                i128_t c  = i128_from_i64(OFFSETS[j]);
                emit_iassign_self_shift(&info, 0, x0, y0, c);
                emit_iassign_self_shift(&info, 1, x0, y0, c);
            }
        }
        for (size_t k = 0u; k < 60u; k++) {
            i128_t x0 = random_int_in_ty(&info, k);
            i128_t y0 = random_int_in_ty(&info, k + 3u);
            i128_t c  = i128_from_i64(OFFSETS[k % n_off]);
            emit_iassign_self_shift(&info, 0, x0, y0, c);
            emit_iassign_self_shift(&info, 1, x0, y0, c);
        }
    }

    /* 1d. IASSIGN_CAST: narrowing, widening, and signedness conversions */
    static const int_ty_t CAST_PAIRS[][2] = {
        { ITY_I64, ITY_I32 }, { ITY_U64, ITY_U32 },
        { ITY_I32, ITY_I16 }, { ITY_U32, ITY_U16 },
        { ITY_I16, ITY_I8  }, { ITY_U16, ITY_U8  },
        { ITY_I32, ITY_U32 }, { ITY_U32, ITY_I32 },
        { ITY_I64, ITY_U64 }, { ITY_U64, ITY_I64 },
        { ITY_I8,  ITY_I32 }, { ITY_U8,  ITY_I32 },
        { ITY_I16, ITY_U32 }, { ITY_U16, ITY_I16 },
        { ITY_I8,  ITY_U8  }, { ITY_U8,  ITY_I8  }
    };
    const size_t n_pairs = sizeof(CAST_PAIRS) / sizeof(CAST_PAIRS[0]);
    for (size_t p = 0u; p < n_pairs; p++) {
        int_ty_info_t src = get_ity_info(CAST_PAIRS[p][0]);
        int_ty_info_t dst = get_ity_info(CAST_PAIRS[p][1]);
        i128_t pool[24];
        size_t np = build_int_pool(&src, pool, 24u);
        for (size_t i = 0u; i < np; i++) {
            emit_iassign_cast(&src, &dst, pool[i], i128_from_i64(0));
            emit_iassign_cast(&src, &dst, pool[i], i128_from_i64(1));
            emit_iassign_cast(&src, &dst, pool[i], i128_from_i64(-1));
        }
        for (size_t k = 0u; k < 30u; k++) {
            i128_t y0 = random_int_in_ty(&src, k);
            i128_t c  = i128_from_i64(OFFSETS[k % n_off]);
            emit_iassign_cast(&src, &dst, y0, c);
        }
    }
}

/* =========================================================================
 * Category 2: Transitive Chains ((x, y) + (y, z) -> (x, z))
 * All 4 sign combinations:
 *   pp: (x + y), (y + z) -> x - z = (x + y) - (y + z)
 *   pm: (x + y), (y - z) -> x + z = (x + y) - (y - z)
 *   mp: (x - y), (y + z) -> x + z = (x - y) + (y + z)
 *   mm: (x - y), (y - z) -> x - z = (x - y) + (y - z)
 * ========================================================================= */

static void emit_itrans(const int_ty_info_t *info, i128_t x, i128_t y, i128_t z) {
    i128_t xpy = i128_add(x, y);
    i128_t xmy = i128_sub(x, y);
    i128_t ypz = i128_add(y, z);
    i128_t ymz = i128_sub(y, z);
    i128_t xpz = i128_add(x, z);
    i128_t xmz = i128_sub(x, z);

    char bx[48], by[48], bz[48];
    char bxpy[48], bxmy[48], bypz[48], bymz[48], bxpz[48], bxmz[48];
    fmt_i128(x, bx, sizeof(bx));
    fmt_i128(y, by, sizeof(by));
    fmt_i128(z, bz, sizeof(bz));
    fmt_i128(xpy, bxpy, sizeof(bxpy));
    fmt_i128(xmy, bxmy, sizeof(bxmy));
    fmt_i128(ypz, bypz, sizeof(bypz));
    fmt_i128(ymz, bymz, sizeof(bymz));
    fmt_i128(xpz, bxpz, sizeof(bxpz));
    fmt_i128(xmz, bxmz, sizeof(bxmz));

    int ov_xpy = i128_in_ty(xpy, info) ? 0 : 1;
    int ov_xmy = i128_in_ty(xmy, info) ? 0 : 1;
    int ov_ypz = i128_in_ty(ypz, info) ? 0 : 1;
    int ov_ymz = i128_in_ty(ymz, info) ? 0 : 1;
    int ov_xpz = i128_in_ty(xpz, info) ? 0 : 1;
    int ov_xmz = i128_in_ty(xmz, info) ? 0 : 1;

    printf("ITRANS\t%s\tpp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\n",
           info->name, bx, by, bz, bxpy, bypz, bxmz, bxpz, ov_xpy, ov_ypz, ov_xmz);
    printf("ITRANS\t%s\tpm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\n",
           info->name, bx, by, bz, bxpy, bymz, bxpz, bxmz, ov_xpy, ov_ymz, ov_xpz);
    printf("ITRANS\t%s\tmp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\n",
           info->name, bx, by, bz, bxmy, bypz, bxpz, bxmz, ov_xmy, ov_ypz, ov_xpz);
    printf("ITRANS\t%s\tmm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\n",
           info->name, bx, by, bz, bxmy, bymz, bxmz, bxpz, ov_xmy, ov_ymz, ov_xmz);
}

static void emit_ftrans_f32(float x, float y, float z) {
    float xpy = f32_add(x, y);
    float xmy = f32_sub(x, y);
    float ypz = f32_add(y, z);
    float ymz = f32_sub(y, z);
    float xpz = f32_add(x, z);
    float xmz = f32_sub(x, z);

    int eq_pp = eval_f32_cmp(CMP_EQ, f32_sub(xpy, ypz), xmz);
    int eq_pm = eval_f32_cmp(CMP_EQ, f32_sub(xpy, ymz), xpz);
    int eq_mp = eval_f32_cmp(CMP_EQ, f32_add(xmy, ypz), xpz);
    int eq_mm = eval_f32_cmp(CMP_EQ, f32_add(xmy, ymz), xmz);

    char bx[24], by[24], bz[24], bxpy[24], bxmy[24], bypz[24], bymz[24], bxpz[24], bxmz[24];
    fmt_f32(x, bx, sizeof(bx)); fmt_f32(y, by, sizeof(by)); fmt_f32(z, bz, sizeof(bz));
    fmt_f32(xpy, bxpy, sizeof(bxpy)); fmt_f32(xmy, bxmy, sizeof(bxmy));
    fmt_f32(ypz, bypz, sizeof(bypz)); fmt_f32(ymz, bymz, sizeof(bymz));
    fmt_f32(xpz, bxpz, sizeof(bxpz)); fmt_f32(xmz, bxmz, sizeof(bxmz));

    printf("FTRANS\tf32\tpp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxpy, bypz, bxpz, bxmz, eq_pp);
    printf("FTRANS\tf32\tpm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxpy, bymz, bxpz, bxmz, eq_pm);
    printf("FTRANS\tf32\tmp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxmy, bypz, bxpz, bxmz, eq_mp);
    printf("FTRANS\tf32\tmm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxmy, bymz, bxpz, bxmz, eq_mm);
}

static void emit_ftrans_f64(double x, double y, double z) {
    double xpy = f64_add(x, y);
    double xmy = f64_sub(x, y);
    double ypz = f64_add(y, z);
    double ymz = f64_sub(y, z);
    double xpz = f64_add(x, z);
    double xmz = f64_sub(x, z);

    int eq_pp = eval_f64_cmp(CMP_EQ, f64_sub(xpy, ypz), xmz);
    int eq_pm = eval_f64_cmp(CMP_EQ, f64_sub(xpy, ymz), xpz);
    int eq_mp = eval_f64_cmp(CMP_EQ, f64_add(xmy, ypz), xpz);
    int eq_mm = eval_f64_cmp(CMP_EQ, f64_add(xmy, ymz), xmz);

    char bx[24], by[24], bz[24], bxpy[24], bxmy[24], bypz[24], bymz[24], bxpz[24], bxmz[24];
    fmt_f64(x, bx, sizeof(bx)); fmt_f64(y, by, sizeof(by)); fmt_f64(z, bz, sizeof(bz));
    fmt_f64(xpy, bxpy, sizeof(bxpy)); fmt_f64(xmy, bxmy, sizeof(bxmy));
    fmt_f64(ypz, bypz, sizeof(bypz)); fmt_f64(ymz, bymz, sizeof(bymz));
    fmt_f64(xpz, bxpz, sizeof(bxpz)); fmt_f64(xmz, bxmz, sizeof(bxmz));

    printf("FTRANS\tf64\tpp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxpy, bypz, bxpz, bxmz, eq_pp);
    printf("FTRANS\tf64\tpm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxpy, bymz, bxpz, bxmz, eq_pm);
    printf("FTRANS\tf64\tmp\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxmy, bypz, bxpz, bxmz, eq_mp);
    printf("FTRANS\tf64\tmm\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n", bx, by, bz, bxmy, bymz, bxpz, bxmz, eq_mm);
}

static void run_category2_transitive_chains(void) {
    for (int t = 0; t < ITY_COUNT; t++) {
        int_ty_info_t info = get_ity_info((int_ty_t)t);
        i128_t pool[24];
        size_t np = build_int_pool(&info, pool, 24u);

        for (size_t i = 0u; i < np; i++) {
            for (size_t j = 0u; j < 4u; j++) {
                i128_t x = pool[i];
                i128_t y = pool[(i + j * 3u + 1u) % np];
                i128_t z = pool[(i * 2u + j * 5u + 2u) % np];
                emit_itrans(&info, x, y, z);
            }
        }
        for (size_t k = 0u; k < 40u; k++) {
            i128_t x = random_int_in_ty(&info, k);
            i128_t y = random_int_in_ty(&info, k + 1u);
            i128_t z = random_int_in_ty(&info, k + 2u);
            emit_itrans(&info, x, y, z);
        }
    }

    const size_t nf32 = sizeof(F32_EDGE_BITS) / sizeof(F32_EDGE_BITS[0]);
    const size_t nf64 = sizeof(F64_EDGE_BITS) / sizeof(F64_EDGE_BITS[0]);
    for (size_t i = 0u; i < nf32; i++) {
        for (size_t j = 0u; j < 4u; j++) {
            float x = bits_to_f32(F32_EDGE_BITS[i]);
            float y = bits_to_f32(F32_EDGE_BITS[(i + j * 5u + 1u) % nf32]);
            float z = bits_to_f32(F32_EDGE_BITS[(i * 3u + j * 7u + 2u) % nf32]);
            emit_ftrans_f32(x, y, z);
        }
    }
    for (size_t k = 0u; k < 50u; k++) {
        float rx = random_finite_f32(k);
        float ry = random_finite_f32(k + 1u);
        float rz = random_finite_f32(k + 2u);
        emit_ftrans_f32(rx, ry, rz);
    }
    for (size_t i = 0u; i < nf64; i++) {
        for (size_t j = 0u; j < 4u; j++) {
            double x = bits_to_f64(F64_EDGE_BITS[i]);
            double y = bits_to_f64(F64_EDGE_BITS[(i + j * 5u + 1u) % nf64]);
            double z = bits_to_f64(F64_EDGE_BITS[(i * 3u + j * 7u + 2u) % nf64]);
            emit_ftrans_f64(x, y, z);
        }
    }
    for (size_t k = 0u; k < 50u; k++) {
        double rx = random_finite_f64(k);
        double ry = random_finite_f64(k + 1u);
        double rz = random_finite_f64(k + 2u);
        emit_ftrans_f64(rx, ry, rz);
    }
}

/* =========================================================================
 * Category 3: Branch Guards (x +- y cmp c, both taken and not-taken)
 * ========================================================================= */

static void emit_iguard(const int_ty_info_t *info, int is_sub, cmp_op_t cmp,
                        i128_t x, i128_t y, i128_t c) {
    i128_t lhs_math = is_sub ? i128_sub(x, y) : i128_add(x, y);
    i128_t lhs_wrap = concrete_touch_ty(wrap_to_ty(lhs_math, info), info);
    int ovf = i128_in_ty(lhs_math, info) ? 0 : 1;
    int t_math = eval_i128_cmp(cmp, lhs_math, c);
    int t_wrap = eval_i128_cmp(cmp, lhs_wrap, c);

    char bx[48], by[48], bc[48], blm[48], blw[48];
    fmt_i128(x, bx, sizeof(bx));
    fmt_i128(y, by, sizeof(by));
    fmt_i128(c, bc, sizeof(bc));
    fmt_i128(lhs_math, blm, sizeof(blm));
    fmt_i128(lhs_wrap, blw, sizeof(blw));
    printf("IGUARD\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\t%d\t%d\n",
           info->name, is_sub ? "sub" : "add", cmp_name(cmp),
           bx, by, bc, blm, blw, ovf, t_math, t_wrap);
}

static void emit_fguard_f32(int is_sub, cmp_op_t cmp, float x, float y, float c) {
    float lhs = is_sub ? f32_sub(x, y) : f32_add(x, y);
    int truth = eval_f32_cmp(cmp, lhs, c);
    char bx[24], by[24], bc[24], bl[24];
    fmt_f32(x, bx, sizeof(bx));
    fmt_f32(y, by, sizeof(by));
    fmt_f32(c, bc, sizeof(bc));
    fmt_f32(lhs, bl, sizeof(bl));
    printf("FGUARD\tf32\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           is_sub ? "sub" : "add", cmp_name(cmp), bx, by, bc, bl, truth);
}

static void emit_fguard_f64(int is_sub, cmp_op_t cmp, double x, double y, double c) {
    double lhs = is_sub ? f64_sub(x, y) : f64_add(x, y);
    int truth = eval_f64_cmp(cmp, lhs, c);
    char bx[24], by[24], bc[24], bl[24];
    fmt_f64(x, bx, sizeof(bx));
    fmt_f64(y, by, sizeof(by));
    fmt_f64(c, bc, sizeof(bc));
    fmt_f64(lhs, bl, sizeof(bl));
    printf("FGUARD\tf64\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           is_sub ? "sub" : "add", cmp_name(cmp), bx, by, bc, bl, truth);
}

static void run_category3_branch_guards(void) {
    i128_t one = i128_from_i64(1);
    for (int t = 0; t < ITY_COUNT; t++) {
        int_ty_info_t info = get_ity_info((int_ty_t)t);
        i128_t pool[24];
        size_t np = build_int_pool(&info, pool, 24u);

        /* Systematic boundary pairs with c in {lhs-1, lhs, lhs+1} to hit both
           taken and not-taken branches across all 6 comparison ops. */
        for (size_t i = 0u; i < np; i++) {
            i128_t x = pool[i];
            i128_t y = pool[(i * 3u + 2u) % np];
            for (int is_sub = 0; is_sub < 2; is_sub++) {
                i128_t lhs = is_sub ? i128_sub(x, y) : i128_add(x, y);
                i128_t cs[3];
                cs[0] = i128_sub(lhs, one);
                cs[1] = lhs;
                cs[2] = i128_add(lhs, one);
                for (size_t ci = 0u; ci < 3u; ci++) {
                    for (int op = 0; op < CMP_COUNT; op++) {
                        emit_iguard(&info, is_sub, (cmp_op_t)op, x, y, cs[ci]);
                    }
                }
            }
        }

        /* Seeded random integer guards */
        for (size_t k = 0u; k < 20u; k++) {
            i128_t x = random_int_in_ty(&info, k);
            i128_t y = random_int_in_ty(&info, k + 1u);
            i128_t c = random_int_in_ty(&info, k + 2u);
            for (int is_sub = 0; is_sub < 2; is_sub++) {
                for (int op = 0; op < CMP_COUNT; op++) {
                    emit_iguard(&info, is_sub, (cmp_op_t)op, x, y, c);
                }
            }
        }
    }

    /* Float branch guards (f32 and f64) */
    const size_t nf32 = sizeof(F32_EDGE_BITS) / sizeof(F32_EDGE_BITS[0]);
    const size_t nf64 = sizeof(F64_EDGE_BITS) / sizeof(F64_EDGE_BITS[0]);
    for (size_t i = 0u; i < nf32; i++) {
        float x = bits_to_f32(F32_EDGE_BITS[i]);
        float y = bits_to_f32(F32_EDGE_BITS[(i * 3u + 1u) % nf32]);
        for (int is_sub = 0; is_sub < 2; is_sub++) {
            float lhs = is_sub ? f32_sub(x, y) : f32_add(x, y);
            float cs[3];
            cs[0] = lhs;
            cs[1] = bits_to_f32(F32_EDGE_BITS[(i * 7u + 3u) % nf32]);
            cs[2] = f32_add(lhs, 1.0f);
            for (size_t ci = 0u; ci < 3u; ci++) {
                for (int op = 0; op < CMP_COUNT; op++) {
                    emit_fguard_f32(is_sub, (cmp_op_t)op, x, y, cs[ci]);
                }
            }
        }
    }
    for (size_t i = 0u; i < nf64; i++) {
        double x = bits_to_f64(F64_EDGE_BITS[i]);
        double y = bits_to_f64(F64_EDGE_BITS[(i * 3u + 1u) % nf64]);
        for (int is_sub = 0; is_sub < 2; is_sub++) {
            double lhs = is_sub ? f64_sub(x, y) : f64_add(x, y);
            double cs[3];
            cs[0] = lhs;
            cs[1] = bits_to_f64(F64_EDGE_BITS[(i * 7u + 3u) % nf64]);
            cs[2] = f64_add(lhs, 1.0);
            for (size_t ci = 0u; ci < 3u; ci++) {
                for (int op = 0; op < CMP_COUNT; op++) {
                    emit_fguard_f64(is_sub, (cmp_op_t)op, x, y, cs[ci]);
                }
            }
        }
    }
}

/* =========================================================================
 * Category 4: Float Edge Cases (-0.0, +0.0, subnormals, large, +-inf, NaN)
 * ========================================================================= */

static void emit_fedge_f32(const char *tag, float x, float y) {
    uint32_t bx_u = f32_to_bits(x);
    uint32_t by_u = f32_to_bits(y);
    float nx  = f32_neg(x);
    float xpy = f32_add(x, y);
    float xmy = f32_sub(x, y);
    float ymx = f32_sub(y, x);
    float rt  = f32_sub(xpy, y);
    int exact_rt = eval_f32_cmp(CMP_EQ, rt, x);

    char sx[24], sy[24], snx[24], sxpy[24], sxmy[24], symx[24], srt[24];
    fmt_f32(x, sx, sizeof(sx));
    fmt_f32(y, sy, sizeof(sy));
    fmt_f32(nx, snx, sizeof(snx));
    fmt_f32(xpy, sxpy, sizeof(sxpy));
    fmt_f32(xmy, sxmy, sizeof(sxmy));
    fmt_f32(ymx, symx, sizeof(symx));
    fmt_f32(rt, srt, sizeof(srt));
    printf("FEDGE\tf32\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           tag, sx, sy, f32_bits_class(bx_u), f32_bits_class(by_u),
           snx, sxpy, sxmy, symx, srt, exact_rt);
}

static void emit_fedge_f64(const char *tag, double x, double y) {
    uint64_t bx_u = f64_to_bits(x);
    uint64_t by_u = f64_to_bits(y);
    double nx  = f64_neg(x);
    double xpy = f64_add(x, y);
    double xmy = f64_sub(x, y);
    double ymx = f64_sub(y, x);
    double rt  = f64_sub(xpy, y);
    int exact_rt = eval_f64_cmp(CMP_EQ, rt, x);

    char sx[24], sy[24], snx[24], sxpy[24], sxmy[24], symx[24], srt[24];
    fmt_f64(x, sx, sizeof(sx));
    fmt_f64(y, sy, sizeof(sy));
    fmt_f64(nx, snx, sizeof(snx));
    fmt_f64(xpy, sxpy, sizeof(sxpy));
    fmt_f64(xmy, sxmy, sizeof(sxmy));
    fmt_f64(ymx, symx, sizeof(symx));
    fmt_f64(rt, srt, sizeof(srt));
    printf("FEDGE\tf64\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           tag, sx, sy, f64_bits_class(bx_u), f64_bits_class(by_u),
           snx, sxpy, sxmy, symx, srt, exact_rt);
}

static void run_category4_float_edges(void) {
    const size_t nf32 = sizeof(F32_EDGE_BITS) / sizeof(F32_EDGE_BITS[0]);
    const size_t nf64 = sizeof(F64_EDGE_BITS) / sizeof(F64_EDGE_BITS[0]);

    /* Full 25x25 Cartesian grid for float and double (625 each) */
    for (size_t i = 0u; i < nf32; i++) {
        for (size_t j = 0u; j < nf32; j++) {
            emit_fedge_f32("grid", bits_to_f32(F32_EDGE_BITS[i]),
                           bits_to_f32(F32_EDGE_BITS[j]));
        }
    }
    for (size_t i = 0u; i < nf64; i++) {
        for (size_t j = 0u; j < nf64; j++) {
            emit_fedge_f64("grid", bits_to_f64(F64_EDGE_BITS[i]),
                           bits_to_f64(F64_EDGE_BITS[j]));
        }
    }

    /* Seeded random finite float/double pairs (500 each) */
    for (size_t k = 0u; k < 500u; k++) {
        float fx = random_finite_f32(k);
        float fy = random_finite_f32(k + 7u);
        emit_fedge_f32("rand", fx, fy);
        double dx = random_finite_f64(k);
        double dy = random_finite_f64(k + 7u);
        emit_fedge_f64("rand", dx, dy);
    }
}

/* =========================================================================
 * Category 5: Join / Merge Diamond Patterns (testing infer_intervals)
 * ========================================================================= */

static void emit_ijoin(const int_ty_info_t *info, const char *pat,
                       i128_t x0, i128_t y0,
                       i128_t xl_m, i128_t yl_m,
                       i128_t xr_m, i128_t yr_m) {
    int ovf = (!i128_in_ty(xl_m, info) || !i128_in_ty(yl_m, info) ||
               !i128_in_ty(xr_m, info) || !i128_in_ty(yr_m, info)) ? 1 : 0;

    i128_t xl = concrete_touch_ty(wrap_to_ty(xl_m, info), info);
    i128_t yl = concrete_touch_ty(wrap_to_ty(yl_m, info), info);
    i128_t xr = concrete_touch_ty(wrap_to_ty(xr_m, info), info);
    i128_t yr = concrete_touch_ty(wrap_to_ty(yr_m, info), info);

    i128_t x_lo   = i128_min(xl, xr);
    i128_t x_hi   = i128_max(xl, xr);
    i128_t y_lo   = i128_min(yl, yr);
    i128_t y_hi   = i128_max(yl, yr);

    i128_t l_xpy  = i128_add(xl, yl);
    i128_t r_xpy  = i128_add(xr, yr);
    i128_t l_xmy  = i128_sub(xl, yl);
    i128_t r_xmy  = i128_sub(xr, yr);

    i128_t xpy_lo = i128_min(l_xpy, r_xpy);
    i128_t xpy_hi = i128_max(l_xpy, r_xpy);
    i128_t xmy_lo = i128_min(l_xmy, r_xmy);
    i128_t xmy_hi = i128_max(l_xmy, r_xmy);

    char bx0[48], by0[48], bxl[48], byl[48], bxr[48], byr[48];
    char bxlo[48], bxhi[48], bylo[48], byhi[48];
    char bplo[48], bphi[48], bmlo[48], bmhi[48];
    fmt_i128(x0, bx0, sizeof(bx0));     fmt_i128(y0, by0, sizeof(by0));
    fmt_i128(xl, bxl, sizeof(bxl));     fmt_i128(yl, byl, sizeof(byl));
    fmt_i128(xr, bxr, sizeof(bxr));     fmt_i128(yr, byr, sizeof(byr));
    fmt_i128(x_lo, bxlo, sizeof(bxlo)); fmt_i128(x_hi, bxhi, sizeof(bxhi));
    fmt_i128(y_lo, bylo, sizeof(bylo)); fmt_i128(y_hi, byhi, sizeof(byhi));
    fmt_i128(xpy_lo, bplo, sizeof(bplo)); fmt_i128(xpy_hi, bphi, sizeof(bphi));
    fmt_i128(xmy_lo, bmlo, sizeof(bmlo)); fmt_i128(xmy_hi, bmhi, sizeof(bmhi));

    printf("IJOIN\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%d\n",
           info->name, pat, bx0, by0, bxl, byl, bxr, byr,
           bxlo, bxhi, bylo, byhi, bplo, bphi, bmlo, bmhi, ovf);
}

static void emit_fjoin_f32(const char *pat, float x0, float y0,
                           float xl, float yl, float xr, float yr) {
    float lp = f32_add(xl, yl), lm = f32_sub(xl, yl);
    float rp = f32_add(xr, yr), rm = f32_sub(xr, yr);
    char s[10][24];
    fmt_f32(x0, s[0], 24u); fmt_f32(y0, s[1], 24u);
    fmt_f32(xl, s[2], 24u); fmt_f32(yl, s[3], 24u);
    fmt_f32(xr, s[4], 24u); fmt_f32(yr, s[5], 24u);
    fmt_f32(lp, s[6], 24u); fmt_f32(lm, s[7], 24u);
    fmt_f32(rp, s[8], 24u); fmt_f32(rm, s[9], 24u);
    printf("FJOIN\tf32\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n",
           pat, s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9]);
}

static void emit_fjoin_f64(const char *pat, double x0, double y0,
                           double xl, double yl, double xr, double yr) {
    double lp = f64_add(xl, yl), lm = f64_sub(xl, yl);
    double rp = f64_add(xr, yr), rm = f64_sub(xr, yr);
    char s[10][24];
    fmt_f64(x0, s[0], 24u); fmt_f64(y0, s[1], 24u);
    fmt_f64(xl, s[2], 24u); fmt_f64(yl, s[3], 24u);
    fmt_f64(xr, s[4], 24u); fmt_f64(yr, s[5], 24u);
    fmt_f64(lp, s[6], 24u); fmt_f64(lm, s[7], 24u);
    fmt_f64(rp, s[8], 24u); fmt_f64(rm, s[9], 24u);
    printf("FJOIN\tf64\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n",
           pat, s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9]);
}

static void run_category5_join_diamonds(void) {
    static const int64_t DELTAS[] = { -16, -3, -1, 0, 1, 3, 16 };
    const size_t nd = sizeof(DELTAS) / sizeof(DELTAS[0]);

    for (int t = 0; t < ITY_COUNT; t++) {
        int_ty_info_t info = get_ity_info((int_ty_t)t);
        i128_t pool[24];
        size_t np = build_int_pool(&info, pool, 24u);

        for (size_t i = 0u; i < np; i++) {
            i128_t x0 = pool[i];
            i128_t y0 = pool[(i * 5u + 1u) % np];
            i128_t d1 = i128_from_i64(DELTAS[i % nd]);
            i128_t d2 = i128_from_i64(DELTAS[(i + 3u) % nd]);

            /* Pattern 1: parallel_shift (preserves x - y == x0 - y0) */
            emit_ijoin(&info, "parallel_shift", x0, y0,
                       i128_add(x0, d1), i128_add(y0, d1),
                       i128_add(x0, d2), i128_add(y0, d2));

            /* Pattern 2: anti_shift (preserves x + y == x0 + y0) */
            emit_ijoin(&info, "anti_shift", x0, y0,
                       i128_add(x0, d1), i128_sub(y0, d1),
                       i128_add(x0, d2), i128_sub(y0, d2));

            /* Pattern 3: same_diff (x = y + d1 vs x = y + d2 on shifted y) */
            i128_t yl = i128_add(y0, i128_from_i64(2));
            i128_t yr = i128_sub(y0, i128_from_i64(2));
            emit_ijoin(&info, "same_diff", x0, y0,
                       i128_add(yl, d1), yl,
                       i128_add(yr, d2), yr);

            /* Pattern 4: same_sum (x = -y + d1 vs x = -y + d2) */
            emit_ijoin(&info, "same_sum", x0, y0,
                       i128_add(i128_neg(yl), d1), yl,
                       i128_add(i128_neg(yr), d2), yr);

            /* Pattern 5: neg_swap (branch L negates x, branch R copies y + d2) */
            emit_ijoin(&info, "neg_swap", x0, y0,
                       i128_add(i128_neg(x0), d1), y0,
                       i128_add(y0, d2), y0);
        }

        /* Seeded random integer join diamonds */
        for (size_t k = 0u; k < 25u; k++) {
            i128_t x0 = random_int_in_ty(&info, k);
            i128_t y0 = random_int_in_ty(&info, k + 1u);
            i128_t d1 = i128_from_i64(DELTAS[next_range(nd)]);
            i128_t d2 = i128_from_i64(DELTAS[next_range(nd)]);
            emit_ijoin(&info, "rand_parallel", x0, y0,
                       i128_add(x0, d1), i128_add(y0, d1),
                       i128_add(x0, d2), i128_add(y0, d2));
            emit_ijoin(&info, "rand_anti", x0, y0,
                       i128_add(x0, d1), i128_sub(y0, d1),
                       i128_add(x0, d2), i128_sub(y0, d2));
        }
    }

    /* Float join/merge diamonds */
    const size_t nf32 = sizeof(F32_EDGE_BITS) / sizeof(F32_EDGE_BITS[0]);
    const size_t nf64 = sizeof(F64_EDGE_BITS) / sizeof(F64_EDGE_BITS[0]);
    for (size_t i = 0u; i < nf32; i++) {
        float x0 = bits_to_f32(F32_EDGE_BITS[i]);
        float y0 = bits_to_f32(F32_EDGE_BITS[(i * 3u + 2u) % nf32]);
        float d1 = 1.0f, d2 = -2.5f;
        emit_fjoin_f32("parallel_shift", x0, y0,
                       f32_add(x0, d1), f32_add(y0, d1),
                       f32_add(x0, d2), f32_add(y0, d2));
        emit_fjoin_f32("anti_shift", x0, y0,
                       f32_add(x0, d1), f32_sub(y0, d1),
                       f32_add(x0, d2), f32_sub(y0, d2));
        emit_fjoin_f32("same_diff", x0, y0,
                       f32_add(y0, d1), y0,
                       f32_add(y0, d2), y0);
        emit_fjoin_f32("neg_swap", x0, y0,
                       f32_add(f32_neg(x0), d1), y0,
                       f32_add(y0, d2), y0);
    }
    for (size_t k = 0u; k < 50u; k++) {
        float x0 = random_finite_f32(k), y0 = random_finite_f32(k + 1u);
        float d1 = random_finite_f32(k + 2u), d2 = random_finite_f32(k + 3u);
        emit_fjoin_f32("rand_parallel", x0, y0,
                       f32_add(x0, d1), f32_add(y0, d1),
                       f32_add(x0, d2), f32_add(y0, d2));
    }

    for (size_t i = 0u; i < nf64; i++) {
        double x0 = bits_to_f64(F64_EDGE_BITS[i]);
        double y0 = bits_to_f64(F64_EDGE_BITS[(i * 3u + 2u) % nf64]);
        double d1 = 1.0, d2 = -2.5;
        emit_fjoin_f64("parallel_shift", x0, y0,
                       f64_add(x0, d1), f64_add(y0, d1),
                       f64_add(x0, d2), f64_add(y0, d2));
        emit_fjoin_f64("anti_shift", x0, y0,
                       f64_add(x0, d1), f64_sub(y0, d1),
                       f64_add(x0, d2), f64_sub(y0, d2));
        emit_fjoin_f64("same_diff", x0, y0,
                       f64_add(y0, d1), y0,
                       f64_add(y0, d2), y0);
        emit_fjoin_f64("neg_swap", x0, y0,
                       f64_add(f64_neg(x0), d1), y0,
                       f64_add(y0, d2), y0);
    }
    for (size_t k = 0u; k < 50u; k++) {
        double x0 = random_finite_f64(k), y0 = random_finite_f64(k + 1u);
        double d1 = random_finite_f64(k + 2u), d2 = random_finite_f64(k + 3u);
        emit_fjoin_f64("rand_parallel", x0, y0,
                       f64_add(x0, d1), f64_add(y0, d1),
                       f64_add(x0, d2), f64_add(y0, d2));
    }
}

int main(void) {
    run_category1_int_assignments();
    run_category2_transitive_chains();
    run_category3_branch_guards();
    run_category4_float_edges();
    run_category5_join_diamonds();
    return 0;
}
