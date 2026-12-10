/* TU 1: RFC 8439 ChaCha20 stream cipher core (chacha20_core.c). */
#include "crypto_pipeline.h"

const uint32_t g_chacha_sigma[4] = {
  0x61707865U, 0x3320646eU, 0x79622d32U, 0x6b206574U
};

uint32_t cc_rotl32(uint32_t v, uint32_t n) {
  uint32_t l = v << n;
  uint32_t r = v >> (32U - n);
  return l | r;
}

void cc_quarter_round(uint32_t s[16], uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
  s[a] = s[a] + s[b];
  s[d] = cc_rotl32(s[d] ^ s[a], 16U);
  s[c] = s[c] + s[d];
  s[b] = cc_rotl32(s[b] ^ s[c], 12U);
  s[a] = s[a] + s[b];
  s[d] = cc_rotl32(s[d] ^ s[a], 8U);
  s[c] = s[c] + s[d];
  s[b] = cc_rotl32(s[b] ^ s[c], 7U);
}

void cc_block(const struct CryptoCtx *ctx, uint32_t out[16]) {
  uint32_t st[16];
  uint32_t ws[16];
  uint32_t i;

  for (i = 0U; i < 4U; i = i + 1U) {
    st[i] = g_chacha_sigma[i];
  }
  for (i = 0U; i < 8U; i = i + 1U) {
    st[4U + i] = ctx->key[i];
  }
  st[12] = ctx->counter;
  st[13] = ctx->nonce[0];
  st[14] = ctx->nonce[1];
  st[15] = ctx->nonce[2];

  for (i = 0U; i < 16U; i = i + 1U) {
    ws[i] = st[i];
  }
  for (i = 0U; i < 10U; i = i + 1U) {
    cc_quarter_round(ws, 0U, 4U, 8U, 12U);
    cc_quarter_round(ws, 1U, 5U, 9U, 13U);
    cc_quarter_round(ws, 2U, 6U, 10U, 14U);
    cc_quarter_round(ws, 3U, 7U, 11U, 15U);
    cc_quarter_round(ws, 0U, 5U, 10U, 15U);
    cc_quarter_round(ws, 1U, 6U, 11U, 12U);
    cc_quarter_round(ws, 2U, 7U, 8U, 13U);
    cc_quarter_round(ws, 3U, 4U, 9U, 14U);
  }
  for (i = 0U; i < 16U; i = i + 1U) {
    out[i] = ws[i] + st[i];
  }
}

void cc_xor_bytes(const struct CryptoCtx *ctx, const uint8_t *in_buf,
                  uint8_t *out_buf, uint32_t len) {
  uint32_t block[16];
  uint32_t i;
  uint32_t bounded = len;
  if (bounded > TLV_MAX_PAYLOAD) {
    bounded = TLV_MAX_PAYLOAD;
  }
  cc_block(ctx, block);
  for (i = 0U; i < bounded; i = i + 1U) {
    uint32_t word = block[i >> 2U];
    uint32_t shift = (i & 3U) * 8U;
    uint8_t ks = (uint8_t)((word >> shift) & 0xFFU);
    out_buf[i] = (uint8_t)(in_buf[i] ^ ks);
  }
}
