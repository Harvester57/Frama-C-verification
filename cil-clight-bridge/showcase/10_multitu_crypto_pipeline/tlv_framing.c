/* TU 2: Authenticated binary TLV framing layer calling ChaCha20 across TUs (tlv_framing.c). */
#include "crypto_pipeline.h"

uint32_t g_frames_processed = 0U;

uint32_t tlv_compute_tag(uint16_t msg_type, const uint8_t *data, uint32_t len) {
  uint32_t h = 2166136261U ^ (uint32_t)msg_type;
  uint32_t i;
  uint32_t bounded = len;
  if (bounded > TLV_MAX_PAYLOAD) {
    bounded = TLV_MAX_PAYLOAD;
  }
  h = h * 16777619U;
  for (i = 0U; i < bounded; i = i + 1U) {
    h = (h ^ (uint32_t)data[i]) * 16777619U;
  }
  return h;
}

int32_t tlv_encode_encrypted(const struct CryptoCtx *ctx,
                             const struct TlvFrame *frame,
                             uint8_t wire[TLV_WIRE_CAPACITY],
                             uint32_t *wire_len) {
  uint32_t plen = (uint32_t)frame->length;
  uint8_t cipher[TLV_MAX_PAYLOAD];
  uint32_t tag;
  uint32_t i;

  if (plen > TLV_MAX_PAYLOAD) {
    return 0;
  }
  for (i = 0U; i < TLV_MAX_PAYLOAD; i = i + 1U) {
    cipher[i] = 0U;
  }
  cc_xor_bytes(ctx, frame->payload, cipher, plen);
  tag = tlv_compute_tag(frame->msg_type, cipher, plen);

  wire[0] = (uint8_t)((frame->msg_type >> 8U) & 0xFFU);
  wire[1] = (uint8_t)(frame->msg_type & 0xFFU);
  wire[2] = (uint8_t)((frame->length >> 8U) & 0xFFU);
  wire[3] = (uint8_t)(frame->length & 0xFFU);
  wire[4] = (uint8_t)((tag >> 24U) & 0xFFU);
  wire[5] = (uint8_t)((tag >> 16U) & 0xFFU);
  wire[6] = (uint8_t)((tag >> 8U) & 0xFFU);
  wire[7] = (uint8_t)(tag & 0xFFU);

  for (i = 0U; i < plen; i = i + 1U) {
    wire[8U + i] = cipher[i];
  }
  *wire_len = 8U + plen;
  g_frames_processed = g_frames_processed + 1U;
  return 1;
}

int32_t tlv_decode_encrypted(const struct CryptoCtx *ctx,
                             const uint8_t wire[TLV_WIRE_CAPACITY],
                             uint32_t wire_len,
                             struct TlvFrame *out_frame) {
  uint16_t mtype;
  uint16_t plen16;
  uint32_t plen;
  uint32_t rx_tag;
  uint32_t exp_tag;
  uint8_t cipher[TLV_MAX_PAYLOAD];
  uint32_t i;

  if (wire_len < 8U) {
    return 0;
  }
  if (wire_len > TLV_WIRE_CAPACITY) {
    return 0;
  }
  mtype = (uint16_t)(((uint32_t)wire[0] << 8U) | (uint32_t)wire[1]);
  plen16 = (uint16_t)(((uint32_t)wire[2] << 8U) | (uint32_t)wire[3]);
  plen = (uint32_t)plen16;
  if (plen > TLV_MAX_PAYLOAD) {
    return 0;
  }
  if ((8U + plen) != wire_len) {
    return 0;
  }
  rx_tag = ((uint32_t)wire[4] << 24U) |
           ((uint32_t)wire[5] << 16U) |
           ((uint32_t)wire[6] << 8U) |
           (uint32_t)wire[7];

  for (i = 0U; i < TLV_MAX_PAYLOAD; i = i + 1U) {
    cipher[i] = 0U;
    out_frame->payload[i] = 0U;
  }
  for (i = 0U; i < plen; i = i + 1U) {
    cipher[i] = wire[8U + i];
  }
  exp_tag = tlv_compute_tag(mtype, cipher, plen);
  if (exp_tag != rx_tag) {
    return 0;
  }
  out_frame->msg_type = mtype;
  out_frame->length = plen16;
  out_frame->tag = rx_tag;
  cc_xor_bytes(ctx, cipher, out_frame->payload, plen);
  g_frames_processed = g_frames_processed + 1U;
  return 1;
}
