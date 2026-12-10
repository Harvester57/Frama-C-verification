/* TU 3: Deterministic Multi-TU Crypto + TLV Pipeline driver (main.c). */
#include "crypto_pipeline.h"

/*@ assigns \nothing; */
extern int putchar(int c);

static uint32_t fnv1a_u32(uint32_t h, uint32_t v) {
  uint32_t i;
  for (i = 0U; i < 4U; i = i + 1U) {
    uint32_t b = (v >> (i * 8U)) & 0xFFU;
    h = (h ^ b) * 16777619U;
  }
  return h;
}

static void print_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int ch;
    if (nib < 10U) {
      ch = (int)('0' + nib);
    } else {
      ch = (int)('a' + (nib - 10U));
    }
    putchar(ch);
  }
  putchar('\n');
}

int main(void) {
  struct CryptoCtx ctx;
  struct TlvFrame tx;
  struct TlvFrame rx;
  uint8_t wire[TLV_WIRE_CAPACITY];
  uint32_t wire_len = 0U;
  uint32_t i;
  uint32_t h = 2166136261U;
  int32_t ok_enc;
  int32_t ok_dec;
  int32_t ok_tamper;

  ctx.key[0] = 0x03020100U;
  ctx.key[1] = 0x07060504U;
  ctx.key[2] = 0x0b0a0908U;
  ctx.key[3] = 0x0f0e0d0cU;
  ctx.key[4] = 0x13121110U;
  ctx.key[5] = 0x17161514U;
  ctx.key[6] = 0x1b1a1918U;
  ctx.key[7] = 0x1f1e1d1cU;
  ctx.nonce[0] = 0x09000000U;
  ctx.nonce[1] = 0x4a000000U;
  ctx.nonce[2] = 0x00000000U;
  ctx.counter = 1U;

  tx.msg_type = 0x0104U;
  tx.length = 16U;
  tx.tag = 0U;
  for (i = 0U; i < TLV_MAX_PAYLOAD; i = i + 1U) {
    tx.payload[i] = (uint8_t)((i * 13U + 7U) & 0xFFU);
    rx.payload[i] = 0U;
  }
  for (i = 0U; i < TLV_WIRE_CAPACITY; i = i + 1U) {
    wire[i] = 0U;
  }

  ok_enc = tlv_encode_encrypted(&ctx, &tx, wire, &wire_len);
  h = fnv1a_u32(h, (uint32_t)ok_enc);
  h = fnv1a_u32(h, wire_len);
  for (i = 0U; i < 24U; i = i + 1U) {
    h = (h ^ (uint32_t)wire[i]) * 16777619U;
  }

  ok_dec = tlv_decode_encrypted(&ctx, wire, wire_len, &rx);
  h = fnv1a_u32(h, (uint32_t)ok_dec);
  h = fnv1a_u32(h, (uint32_t)rx.msg_type);
  h = fnv1a_u32(h, rx.tag);
  for (i = 0U; i < 16U; i = i + 1U) {
    uint32_t match = 0U;
    if (rx.payload[i] == tx.payload[i]) {
      match = 1U;
    }
    h = fnv1a_u32(h, match);
    h = (h ^ (uint32_t)rx.payload[i]) * 16777619U;
  }

  /* Verify authentication rejects a tampered ciphertext byte */
  wire[10] = (uint8_t)(wire[10] ^ 0x01U);
  ok_tamper = tlv_decode_encrypted(&ctx, wire, wire_len, &rx);
  h = fnv1a_u32(h, (uint32_t)ok_tamper);
  h = fnv1a_u32(h, g_frames_processed);
  h = fnv1a_u32(h, g_chacha_sigma[0]);

  print_hex32(h);
  return 0;
}
