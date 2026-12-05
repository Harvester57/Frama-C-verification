/* Real C99 byte-level memory ground-truth oracle for Offsetmap_core verification.
   Compiled with both gcc and clang under -std=c99 -Wall -Wextra -Werror
   (-O2 and -O0) inside framac-analysis:latest, verified bit-for-bit identical
   via cmp. Executes concrete, strictly UB-free C99 byte-buffer operations
   (memcpy-based aligned/unaligned loads & stores for all 8 fixed-width integer
   types, memset, non-overlapping memcpy slices, sub-byte/cross-byte bitfield
   extraction, C99 union/struct type punning, and multi-step mutation sequences)
   across deterministic boundary grids plus seeded random sweeps. */

#include <inttypes.h>
#include <limits.h>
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

static size_t next_range(size_t bound) {
    return (size_t)(next_u64() % (uint64_t)bound);
}

/* Prevent compile-time constant folding of buffer contents while staying UB-free. */
static void touch_buf(uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) {
        volatile uint8_t b = buf[i];
        buf[i] = b;
    }
}

static void fmt_hex(const uint8_t *buf, size_t n, char *out) {
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        out[2 * i]     = hex[(buf[i] >> 4) & 0x0fu];
        out[2 * i + 1] = hex[buf[i] & 0x0fu];
    }
    out[2 * n] = '\0';
}

typedef enum {
    TY_U8 = 0,
    TY_I8,
    TY_U16,
    TY_I16,
    TY_U32,
    TY_I32,
    TY_U64,
    TY_I64,
    TY_COUNT
} int_ty_t;

static const char *ty_name(int_ty_t t) {
    switch (t) {
        case TY_U8:  return "u8";
        case TY_I8:  return "i8";
        case TY_U16: return "u16";
        case TY_I16: return "i16";
        case TY_U32: return "u32";
        case TY_I32: return "i32";
        case TY_U64: return "u64";
        case TY_I64: return "i64";
        default:     return "u8";
    }
}

static size_t ty_bytes(int_ty_t t) {
    switch (t) {
        case TY_U8:
        case TY_I8:  return 1u;
        case TY_U16:
        case TY_I16: return 2u;
        case TY_U32:
        case TY_I32: return 4u;
        case TY_U64:
        case TY_I64: return 8u;
        default:     return 1u;
    }
}

static bool ty_signed(int_ty_t t) {
    return t == TY_I8 || t == TY_I16 || t == TY_I32 || t == TY_I64;
}

/* UB-free memcpy-based concrete store of typed value at arbitrary byte offset. */
static void store_typed(uint8_t *buf, size_t off, int_ty_t ty, uint64_t uval, int64_t sval) {
    switch (ty) {
        case TY_U8: {
            uint8_t v = (uint8_t)uval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_I8: {
            int8_t v = (int8_t)sval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_U16: {
            uint16_t v = (uint16_t)uval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_I16: {
            int16_t v = (int16_t)sval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_U32: {
            uint32_t v = (uint32_t)uval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_I32: {
            int32_t v = (int32_t)sval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_U64: {
            uint64_t v = uval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        case TY_I64: {
            int64_t v = sval;
            memcpy(buf + off, &v, sizeof(v));
            break;
        }
        default:
            break;
    }
}

/* UB-free memcpy-based concrete load of typed value at arbitrary byte offset. */
static void load_typed(const uint8_t *buf, size_t off, int_ty_t ty, char *out, size_t out_sz) {
    switch (ty) {
        case TY_U8: {
            uint8_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRIu64, (uint64_t)v);
            break;
        }
        case TY_I8: {
            int8_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRId64, (int64_t)v);
            break;
        }
        case TY_U16: {
            uint16_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRIu64, (uint64_t)v);
            break;
        }
        case TY_I16: {
            int16_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRId64, (int64_t)v);
            break;
        }
        case TY_U32: {
            uint32_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRIu64, (uint64_t)v);
            break;
        }
        case TY_I32: {
            int32_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRId64, (int64_t)v);
            break;
        }
        case TY_U64: {
            uint64_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRIu64, v);
            break;
        }
        case TY_I64: {
            int64_t v = 0;
            memcpy(&v, buf + off, sizeof(v));
            snprintf(out, out_sz, "%" PRId64, v);
            break;
        }
        default:
            snprintf(out, out_sz, "0");
            break;
    }
}

static void fmt_typed_val(int_ty_t ty, uint64_t uval, int64_t sval, char *out, size_t out_sz) {
    switch (ty) {
        case TY_U8:  snprintf(out, out_sz, "%" PRIu64, (uint64_t)(uint8_t)uval); break;
        case TY_I8:  snprintf(out, out_sz, "%" PRId64, (int64_t)(int8_t)sval); break;
        case TY_U16: snprintf(out, out_sz, "%" PRIu64, (uint64_t)(uint16_t)uval); break;
        case TY_I16: snprintf(out, out_sz, "%" PRId64, (int64_t)(int16_t)sval); break;
        case TY_U32: snprintf(out, out_sz, "%" PRIu64, (uint64_t)(uint32_t)uval); break;
        case TY_I32: snprintf(out, out_sz, "%" PRId64, (int64_t)(int32_t)sval); break;
        case TY_U64: snprintf(out, out_sz, "%" PRIu64, uval); break;
        case TY_I64: snprintf(out, out_sz, "%" PRId64, sval); break;
        default:     snprintf(out, out_sz, "0"); break;
    }
}

static void fill_pattern(uint8_t *buf, size_t n, size_t pat_idx) {
    switch (pat_idx % 6u) {
        case 0u:
            memset(buf, 0x00, n);
            break;
        case 1u:
            memset(buf, 0xff, n);
            break;
        case 2u:
            for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)(i * 17u + 1u);
            break;
        case 3u:
            for (size_t i = 0; i < n; i++) buf[i] = (i & 1u) ? 0xaau : 0x55u;
            break;
        case 4u:
            for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)(0xf0u ^ (uint8_t)(i * 13u));
            break;
        default:
            for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)(next_u64() & 0xffu);
            break;
    }
}

/* 1. Typed aligned & unaligned store + overlapping/mixed-width load sweeps. */
static void sweep_store_load(void) {
    const uint64_t u_edges[] = {
        UINT64_C(0),
        UINT64_C(1),
        UINT64_C(0x7f),
        UINT64_C(0x80),
        UINT64_C(0xff),
        UINT64_C(0x0102),
        UINT64_C(0x7fff),
        UINT64_C(0x8000),
        UINT64_C(0xffff),
        UINT64_C(0x01234567),
        UINT64_C(0x7fffffff),
        UINT64_C(0x80000000),
        UINT64_C(0xdeadbeef),
        UINT64_C(0xffffffff),
        UINT64_C(0x0123456789abcdef),
        UINT64_C(0x7fffffffffffffff),
        UINT64_C(0x8000000000000000),
        UINT64_C(0xffffffffffffffff)
    };
    const int64_t s_edges[] = {
        INT64_C(0),
        INT64_C(1),
        INT64_C(-1),
        INT64_C(127),
        INT64_C(-128),
        INT64_C(32767),
        INT64_C(-32768),
        INT64_C(2147483647),
        INT64_C(-2147483648),
        INT64_C(0x0123456789abcdef),
        INT64_MAX,
        INT64_MIN
    };

    const size_t N = 16u;
    uint8_t buf[16];
    char hex_init[33], hex_final[33], sv_str[32], lv_str[32];

    /* Deterministic aligned + unaligned cross-width matrix */
    size_t pat = 0u;
    for (int st = 0; st < TY_COUNT; st++) {
        int_ty_t sty = (int_ty_t)st;
        size_t ssz = ty_bytes(sty);
        size_t val_count = ty_signed(sty)
            ? (sizeof(s_edges) / sizeof(s_edges[0]))
            : (sizeof(u_edges) / sizeof(u_edges[0]));

        for (size_t vi = 0; vi < val_count; vi++) {
            uint64_t uv = ty_signed(sty) ? 0u : u_edges[vi];
            int64_t sv = ty_signed(sty) ? s_edges[vi] : 0;

            /* Test 3 store offsets: 0 (aligned), 1 (unaligned), N - ssz (end boundary) */
            size_t s_offs[3];
            s_offs[0] = 0u;
            s_offs[1] = (N - ssz >= 1u) ? 1u : 0u;
            s_offs[2] = N - ssz;

            for (size_t oi = 0; oi < 3u; oi++) {
                size_t soff = s_offs[oi];
                fill_pattern(buf, N, pat++);
                touch_buf(buf, N);
                fmt_hex(buf, N, hex_init);

                store_typed(buf, soff, sty, uv, sv);
                touch_buf(buf, N);
                fmt_hex(buf, N, hex_final);
                fmt_typed_val(sty, uv, sv, sv_str, sizeof(sv_str));

                /* Read back with same type, narrower/wider overlapping types */
                for (int lt = 0; lt < TY_COUNT; lt++) {
                    int_ty_t lty = (int_ty_t)lt;
                    size_t lsz = ty_bytes(lty);
                    size_t loff = (soff + lsz <= N) ? soff : (N - lsz);
                    load_typed(buf, loff, lty, lv_str, sizeof(lv_str));
                    printf("STORE_LOAD %zu %s %s %zu %s %s %zu %s %s\n",
                           N, hex_init, ty_name(sty), soff, sv_str,
                           ty_name(lty), loff, lv_str, hex_final);
                }
            }
        }
    }

    /* Seeded random unaligned mixed-width store/load sweep */
    for (size_t k = 0; k < 600u; k++) {
        for (size_t i = 0; i < N; i++) buf[i] = (uint8_t)(next_u64() & 0xffu);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_init);

        int_ty_t sty = (int_ty_t)next_range(TY_COUNT);
        int_ty_t lty = (int_ty_t)next_range(TY_COUNT);
        size_t ssz = ty_bytes(sty);
        size_t lsz = ty_bytes(lty);
        size_t soff = next_range(N - ssz + 1u);
        size_t loff = next_range(N - lsz + 1u);
        uint64_t rbits = next_u64();
        int64_t sbits = 0;
        memcpy(&sbits, &rbits, sizeof(sbits));

        store_typed(buf, soff, sty, rbits, sbits);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_final);
        fmt_typed_val(sty, rbits, sbits, sv_str, sizeof(sv_str));
        load_typed(buf, loff, lty, lv_str, sizeof(lv_str));

        printf("STORE_LOAD %zu %s %s %zu %s %s %zu %s %s\n",
               N, hex_init, ty_name(sty), soff, sv_str,
               ty_name(lty), loff, lv_str, hex_final);
    }
}

/* 2. memset sweep: zero-fill, 0xff-fill, arbitrary byte fill + boundary-straddling loads. */
static void sweep_memset(void) {
    const uint8_t fills[] = { 0x00u, 0xffu, 0x01u, 0x5au, 0x7fu, 0x80u, 0xa5u };
    const size_t N = 16u;
    uint8_t buf[16];
    char hex_init[33], hex_final[33], lv_str[32];

    for (size_t fi = 0; fi < sizeof(fills) / sizeof(fills[0]); fi++) {
        uint8_t f = fills[fi];
        for (size_t off = 0; off < N; off += 3u) {
            for (size_t len = 1u; len <= N - off; len = (len == 1u) ? 4u : (len + 5u)) {
                fill_pattern(buf, N, fi + off + len);
                touch_buf(buf, N);
                fmt_hex(buf, N, hex_init);

                memset(buf + off, (int)f, len);
                touch_buf(buf, N);
                fmt_hex(buf, N, hex_final);

                int_ty_t lty = (int_ty_t)((fi + off + len) % TY_COUNT);
                size_t lsz = ty_bytes(lty);
                size_t loff = (off > 0u && off - 1u + lsz <= N) ? (off - 1u) : ((off + lsz <= N) ? off : (N - lsz));
                load_typed(buf, loff, lty, lv_str, sizeof(lv_str));

                printf("MEMSET %zu %s %zu %u %zu %s %zu %s %s\n",
                       N, hex_init, off, (unsigned)f, len,
                       ty_name(lty), loff, lv_str, hex_final);
            }
        }
    }

    /* Seeded random memset sweep */
    for (size_t k = 0; k < 250u; k++) {
        for (size_t i = 0; i < N; i++) buf[i] = (uint8_t)(next_u64() & 0xffu);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_init);

        size_t off = next_range(N);
        size_t len = 1u + next_range(N - off);
        uint8_t f = (k % 5u == 0u) ? 0x00u : (uint8_t)(next_u64() & 0xffu);
        memset(buf + off, (int)f, len);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_final);

        int_ty_t lty = (int_ty_t)next_range(TY_COUNT);
        size_t lsz = ty_bytes(lty);
        size_t loff = next_range(N - lsz + 1u);
        load_typed(buf, loff, lty, lv_str, sizeof(lv_str));

        printf("MEMSET %zu %s %zu %u %zu %s %zu %s %s\n",
               N, hex_init, off, (unsigned)f, len,
               ty_name(lty), loff, lv_str, hex_final);
    }
}

/* 3. Non-overlapping memcpy slice sweep across separate src & dst buffers. */
static void sweep_memcpy(void) {
    const size_t N = 16u;
    uint8_t src[16], dst[16];
    char hex_src[33], hex_dst[33], hex_final[33], lv_str[32];

    for (size_t k = 0; k < 450u; k++) {
        fill_pattern(src, N, k);
        fill_pattern(dst, N, k + 3u);
        touch_buf(src, N);
        touch_buf(dst, N);
        fmt_hex(src, N, hex_src);
        fmt_hex(dst, N, hex_dst);

        size_t len = 1u + next_range(N);
        size_t soff = next_range(N - len + 1u);
        size_t doff = next_range(N - len + 1u);

        memcpy(dst + doff, src + soff, len);
        touch_buf(dst, N);
        fmt_hex(dst, N, hex_final);

        int_ty_t lty = (int_ty_t)next_range(TY_COUNT);
        size_t lsz = ty_bytes(lty);
        size_t loff = next_range(N - lsz + 1u);
        load_typed(dst, loff, lty, lv_str, sizeof(lv_str));

        printf("MEMCPY %zu %s %s %zu %zu %zu %s %zu %s %s\n",
               N, hex_src, hex_dst, soff, doff, len,
               ty_name(lty), loff, lv_str, hex_final);
    }
}

/* 4. Sub-byte & cross-byte bitfield extraction sweep (UB-free uint64_t shifts & masks). */
static uint64_t extract_bits_concrete(const uint8_t *buf, size_t bit_off, size_t bit_width, bool is_le) {
    /* Extract bit_width bits (1 <= bit_width <= 32) starting at bit_off in buf.
       For LE: bit position p = 8*byte + b has value (buf[byte] >> b) & 1, placed at bit (p - bit_off).
       For BE: bit position p = 8*byte + b has value (buf[byte] >> (7 - b)) & 1, placed MSB-first. */
    uint64_t acc = UINT64_C(0);
    for (size_t i = 0; i < bit_width; i++) {
        size_t p = bit_off + i;
        size_t byte_idx = p / 8u;
        size_t bit_in_byte = p % 8u;
        uint64_t b = is_le
            ? (uint64_t)((buf[byte_idx] >> bit_in_byte) & 1u)
            : (uint64_t)((buf[byte_idx] >> (7u - bit_in_byte)) & 1u);
        if (is_le) {
            acc |= (b << i);
        } else {
            acc = (acc << 1u) | b;
        }
    }
    return acc;
}

static void sweep_bitfields(bool is_le) {
    const size_t N = 16u;
    uint8_t buf[16];
    char hex_init[33];

    /* Deterministic bitfield widths (sub-byte, cross-byte, unaligned multi-byte) */
    const size_t widths[] = { 1u, 2u, 3u, 4u, 5u, 7u, 8u, 9u, 11u, 13u, 15u, 16u, 17u, 23u, 24u, 31u, 32u };
    for (size_t wi = 0; wi < sizeof(widths) / sizeof(widths[0]); wi++) {
        size_t w = widths[wi];
        for (size_t pat = 0; pat < 5u; pat++) {
            fill_pattern(buf, N, pat);
            touch_buf(buf, N);
            fmt_hex(buf, N, hex_init);
            /* Test several bit offsets: byte-aligned, +1, +3, +5, +7, near-end */
            size_t max_off = N * 8u - w;
            size_t offs[5] = {
                0u,
                (max_off >= 1u) ? 1u : 0u,
                (max_off >= 5u) ? 5u : max_off,
                (max_off >= 13u) ? 13u : max_off,
                max_off
            };
            for (size_t oi = 0; oi < 5u; oi++) {
                uint64_t extracted = extract_bits_concrete(buf, offs[oi], w, is_le);
                printf("BITFIELD %zu %s %zu %zu %" PRIu64 "\n",
                       N, hex_init, offs[oi], w, extracted);
            }
        }
    }

    /* Seeded random bitfield extractions */
    for (size_t k = 0; k < 400u; k++) {
        for (size_t i = 0; i < N; i++) buf[i] = (uint8_t)(next_u64() & 0xffu);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_init);
        size_t w = 1u + next_range(32u);
        size_t boff = next_range(N * 8u - w + 1u);
        uint64_t extracted = extract_bits_concrete(buf, boff, w, is_le);
        printf("BITFIELD %zu %s %zu %zu %" PRIu64 "\n",
               N, hex_init, boff, w, extracted);
    }
}

/* 5. C99 union / struct byte-level type punning sweep. */
typedef union {
    uint64_t u64;
    int64_t  i64;
    uint32_t u32[2];
    int32_t  i32[2];
    uint16_t u16[4];
    int16_t  i16[4];
    uint8_t  u8[8];
    int8_t   i8[8];
} pun_union_t;

typedef struct {
    uint16_t a;
    uint8_t  b;
    int8_t   c;
    int32_t  d;
} packed_fields_t;

static void sweep_type_punning(void) {
    const uint64_t patterns[] = {
        UINT64_C(0x0000000000000000),
        UINT64_C(0xffffffffffffffff),
        UINT64_C(0x0123456789abcdef),
        UINT64_C(0xfedcba9876543210),
        UINT64_C(0x8000000000000000),
        UINT64_C(0x7fffffffffffffff),
        UINT64_C(0x00ff00ff807f807f),
        UINT64_C(0xdeadbeefcafebabe)
    };

    for (size_t i = 0; i < 80u; i++) {
        uint64_t val = (i < sizeof(patterns) / sizeof(patterns[0])) ? patterns[i] : next_u64();
        pun_union_t u;
        memset(&u, 0, sizeof(u));
        u.u64 = val;

        uint8_t raw[8];
        memcpy(raw, &u, sizeof(raw));
        touch_buf(raw, sizeof(raw));

        /* Also verify struct layout overlay via memcpy (zero padding: 2+1+1+4 = 8 bytes) */
        packed_fields_t pf;
        memset(&pf, 0, sizeof(pf));
        memcpy(&pf, raw, sizeof(pf));

        char hex[17];
        fmt_hex(raw, 8u, hex);

        /* Emit union-punned reads as concrete PUN records */
        printf("PUN 8 %s u64 0 %" PRIu64 " i64 0 %" PRId64 "\n", hex, u.u64, u.i64);
        printf("PUN 8 %s u32 0 %" PRIu64 " i32 4 %" PRId64 "\n",
               hex, (uint64_t)u.u32[0], (int64_t)u.i32[1]);
        printf("PUN 8 %s u16 0 %" PRIu64 " i16 2 %" PRId64 "\n",
               hex, (uint64_t)pf.a, (int64_t)u.i16[1]);
        printf("PUN 8 %s u8 2 %" PRIu64 " i8 3 %" PRId64 "\n",
               hex, (uint64_t)pf.b, (int64_t)pf.c);
        printf("PUN 8 %s i32 4 %" PRId64 " u16 6 %" PRIu64 "\n",
               hex, (int64_t)pf.d, (uint64_t)u.u16[3]);
    }
}

/* 6. Multi-step buffer mutation sequences (store + memset + non-overlapping memcpy + reads). */
static void sweep_sequences(void) {
    const size_t N = 24u;
    uint8_t buf[24];
    char hex_init[49], hex_final[49], sv_str[32], lv_str[32];

    for (size_t seq = 0; seq < 120u; seq++) {
        fill_pattern(buf, N, seq);
        touch_buf(buf, N);
        fmt_hex(buf, N, hex_init);
        printf("SEQ_BEGIN %zu %zu %s\n", seq, N, hex_init);

        for (size_t step = 0; step < 8u; step++) {
            size_t kind = next_range(10u);
            if (kind < 5u) {
                /* Typed store */
                int_ty_t sty = (int_ty_t)next_range(TY_COUNT);
                size_t ssz = ty_bytes(sty);
                size_t soff = next_range(N - ssz + 1u);
                uint64_t rbits = next_u64();
                int64_t sbits = 0;
                memcpy(&sbits, &rbits, sizeof(sbits));
                store_typed(buf, soff, sty, rbits, sbits);
                touch_buf(buf, N);
                fmt_typed_val(sty, rbits, sbits, sv_str, sizeof(sv_str));
                printf("SEQ_STORE %s %zu %s\n", ty_name(sty), soff, sv_str);
            } else if (kind < 8u) {
                /* memset */
                size_t off = next_range(N);
                size_t len = 1u + next_range(N - off);
                uint8_t f = (step % 3u == 0u) ? 0x00u : (uint8_t)(next_u64() & 0xffu);
                memset(buf + off, (int)f, len);
                touch_buf(buf, N);
                printf("SEQ_MEMSET %zu %u %zu\n", off, (unsigned)f, len);
            } else {
                /* Strictly non-overlapping intra-buffer memcpy (left half <-> right half) */
                size_t half = N / 2u;
                size_t len = 1u + next_range(half);
                size_t off_l = next_range(half - len + 1u);
                size_t off_r = half + next_range(half - len + 1u);
                size_t soff = (step & 1u) ? off_l : off_r;
                size_t doff = (step & 1u) ? off_r : off_l;
                memcpy(buf + doff, buf + soff, len);
                touch_buf(buf, N);
                printf("SEQ_MEMCPY %zu %zu %zu\n", soff, doff, len);
            }

            /* Intermediate concrete typed read check */
            int_ty_t lty = (int_ty_t)next_range(TY_COUNT);
            size_t lsz = ty_bytes(lty);
            size_t loff = next_range(N - lsz + 1u);
            load_typed(buf, loff, lty, lv_str, sizeof(lv_str));
            printf("SEQ_CHECK %s %zu %s\n", ty_name(lty), loff, lv_str);
        }

        touch_buf(buf, N);
        fmt_hex(buf, N, hex_final);
        printf("SEQ_END %s\n", hex_final);
    }
}

int main(void) {
    uint16_t probe = UINT16_C(1);
    uint8_t b0 = 0u;
    memcpy(&b0, &probe, sizeof(b0));
    bool is_le = (b0 == 1u);

    printf("ENDIAN %s\n", is_le ? "le" : "be");
    sweep_store_load();
    sweep_memset();
    sweep_memcpy();
    sweep_bitfields(is_le);
    sweep_type_punning();
    sweep_sequences();
    return 0;
}
