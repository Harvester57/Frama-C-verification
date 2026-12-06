/* C99 Bitwise-Offsetmap Ground-Truth Oracle
 * Compiled four ways (gcc/clang, -O2/-O0) with -std=c99 -Wall -Wextra -Werror
 * and verified clean under Clang AddressSanitizer + UndefinedBehaviorSanitizer.
 * Outputs deterministic tagged records checked against both Frama-C Eva
 * (-eva-domains bitwise) and extracted Bitwise_offsm_rocq.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdbool.h>

static uint32_t f32_to_u32(float x) {
    uint32_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static float u32_to_f32(uint32_t u) {
    float x = 0.0f;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static uint64_t f64_to_u64(double x) {
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static double u64_to_f64(uint64_t u) {
    double x = 0.0;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static uint32_t read_u32_le(const uint8_t b[4]) {
    return ((uint32_t)b[0]) |
           ((uint32_t)b[1] << 8) |
           ((uint32_t)b[2] << 16) |
           ((uint32_t)b[3] << 24);
}

static uint32_t read_u32_be(const uint8_t b[4]) {
    return ((uint32_t)b[0] << 24) |
           ((uint32_t)b[1] << 16) |
           ((uint32_t)b[2] << 8) |
           ((uint32_t)b[3]);
}

int main(void) {
    /* 1. Integer casts: zero-extend, sign-extend, truncation, _Bool cast */
    static const uint8_t u8_inputs[] = { 0u, 1u, 2u, 42u, 127u, 128u, 255u };
    for (size_t i = 0; i < sizeof(u8_inputs) / sizeof(u8_inputs[0]); ++i) {
        uint8_t u = u8_inputs[i];
        int8_t s = (int8_t)u;
        uint32_t zext = (uint32_t)u;
        int32_t sext = (int32_t)s;
        uint8_t trunc_back = (uint8_t)zext;
        bool b_val = (_Bool)zext;
        printf("OR|cast8_32|%zu|%u|%u|%d|%u|%d\n",
               i, (unsigned)u, (unsigned)zext, (int)sext, (unsigned)trunc_back, (int)b_val);
    }

    static const uint32_t u32_bool_inputs[] = { 0u, 1u, 2u, 4u, 254u, 0x80000000u, 0xffffffffu };
    for (size_t i = 0; i < sizeof(u32_bool_inputs) / sizeof(u32_bool_inputs[0]); ++i) {
        uint32_t x = u32_bool_inputs[i];
        bool b = (_Bool)x;
        uint8_t b_u8 = (uint8_t)b;
        printf("OR|bool_cast|%zu|%08x|%u\n", i, (unsigned)x, (unsigned)b_u8);
    }

    /* 2. Bitwise unary/binary operations and shifts (well-defined C99 unsigned) */
    static const uint32_t a_vals[] = { 0x00000000u, 0x12345678u, 0x80000001u, 0xa5a5a5a5u, 0xffffffffu };
    static const uint32_t b_vals[] = { 0x00ff00ffu, 0xf0f0f0f0u, 0x0000ffffu, 0x5a5a5a5au, 0x80000000u };
    static const unsigned shifts[] = { 0u, 1u, 3u, 7u, 8u, 13u, 16u, 24u, 31u };

    for (size_t i = 0; i < sizeof(a_vals) / sizeof(a_vals[0]); ++i) {
        uint32_t a = a_vals[i];
        uint32_t b = b_vals[i];
        printf("OR|bitops32|%zu|%08x|%08x|%08x|%08x|%08x|%08x\n",
               i, (unsigned)a, (unsigned)b,
               (unsigned)(~a), (unsigned)(a & b), (unsigned)(a | b), (unsigned)(a ^ b));
        for (size_t j = 0; j < sizeof(shifts) / sizeof(shifts[0]); ++j) {
            unsigned k = shifts[j];
            uint32_t shl = (k == 0u) ? a : (a << k);
            uint32_t shr = (k == 0u) ? a : (a >> k);
            printf("OR|shift32|%zu_%zu|%08x|%u|%08x|%08x\n",
                   i, j, (unsigned)a, k, (unsigned)shl, (unsigned)shr);
        }
    }

    /* 3. Signed arithmetic right shifts on non-negative values + widening bitmasks */
    static const int32_t s32_pos[] = { 0, 1, 7, 255, 0x12345678, 0x7fffffff };
    for (size_t i = 0; i < sizeof(s32_pos) / sizeof(s32_pos[0]); ++i) {
        int32_t x = s32_pos[i];
        int32_t s3 = x >> 3;
        uint32_t masked = ((uint32_t)x >> 4) & 0xfffu;
        printf("OR|signed_pos_shift|%zu|%d|%d|%08x\n", i, (int)x, (int)s3, (unsigned)masked);
    }

    /* 4. IEEE-754 float32 / float64 bit-punning (+0.0, -0.0, 1.0, qNaN, XOR sign bit) */
    uint32_t pzero32 = f32_to_u32(0.0f);
    uint32_t nzero32 = f32_to_u32(-0.0f);
    uint32_t one32   = f32_to_u32(1.0f);
    uint32_t flipped32 = nzero32 ^ 0x80000000u;
    float round_pzero = u32_to_f32(flipped32);
    uint32_t qnan32_u = 0x7fc00001u;
    uint32_t not_one32 = ~one32;
    printf("OR|f32_bits|%08x|%08x|%08x|%08x|%08x|%08x|%08x\n",
           (unsigned)pzero32, (unsigned)nzero32, (unsigned)one32,
           (unsigned)flipped32, (unsigned)f32_to_u32(round_pzero),
           (unsigned)qnan32_u, (unsigned)not_one32);

    uint64_t pzero64 = f64_to_u64(0.0);
    uint64_t nzero64 = f64_to_u64(-0.0);
    uint64_t val64   = f64_to_u64(1.5);
    uint64_t flip64  = nzero64 ^ 0x8000000000000000ULL;
    double round64   = u64_to_f64(flip64);
    printf("OR|f64_bits|%016llx|%016llx|%016llx|%016llx|%016llx\n",
           (unsigned long long)pzero64,
           (unsigned long long)nzero64,
           (unsigned long long)val64,
           (unsigned long long)flip64,
           (unsigned long long)f64_to_u64(round64));

    /* 5. Byte-slice & LE/BE endianness composition and partial overwrites */
    uint8_t buf[8] = { 0x11u, 0x22u, 0x33u, 0x44u, 0x55u, 0x66u, 0x77u, 0x88u };
    uint32_t le0 = read_u32_le(buf);
    uint32_t be0 = read_u32_be(buf);
    uint8_t partial[8];
    memcpy(partial, buf, sizeof(buf));
    partial[1] = 0xaau;
    partial[2] = 0xbbu;
    uint32_t le_over = read_u32_le(partial);
    uint32_t be_over = read_u32_be(partial);
    /* Non-byte-aligned 5-bit extraction across bytes 0..1 */
    uint16_t b01 = (uint16_t)(((uint16_t)buf[1] << 8) | (uint16_t)buf[0]);
    uint16_t slice5 = (uint16_t)((b01 >> 5) & 0x1fu);
    printf("OR|slices|%08x|%08x|%08x|%08x|%04x\n",
           (unsigned)le0, (unsigned)be0, (unsigned)le_over, (unsigned)be_over, (unsigned)slice5);

    /* 6. Unaligned/bitfield struct packing */
    struct {
        uint8_t low4;
        uint8_t mid4;
        uint16_t hi16;
    } pk = { 0x0au, 0x05u, 0xbeefu };
    uint32_t packed = ((uint32_t)(pk.low4 & 0x0fu)) |
                      ((uint32_t)(pk.mid4 & 0x0fu) << 4) |
                      ((uint32_t)pk.hi16 << 8);
    printf("OR|pack|%06x\n", (unsigned)packed);

    return 0;
}
