/* Showcase 10 (Multi-TU): RFC 8439 ChaCha20 + Binary TLV Authenticated Framing Pipeline.
   Shared header defining cross-TU structs, globals (readonly + mutable), and prototypes. */
#ifndef FC_CERTC_CRYPTO_PIPELINE_H
#define FC_CERTC_CRYPTO_PIPELINE_H

#include <stdint.h>

#define TLV_MAX_PAYLOAD 32U
#define TLV_WIRE_CAPACITY 48U

struct CryptoCtx {
  uint32_t key[8];
  uint32_t nonce[3];
  uint32_t counter;
};

struct TlvFrame {
  uint16_t msg_type;
  uint16_t length;
  uint32_t tag;
  uint8_t payload[TLV_MAX_PAYLOAD];
};

extern const uint32_t g_chacha_sigma[4];
extern uint32_t g_frames_processed;

/* chacha20_core.c exports */
extern uint32_t cc_rotl32(uint32_t v, uint32_t n);
extern void cc_quarter_round(uint32_t s[16], uint32_t a, uint32_t b, uint32_t c, uint32_t d);
extern void cc_block(const struct CryptoCtx *ctx, uint32_t out[16]);
extern void cc_xor_bytes(const struct CryptoCtx *ctx, const uint8_t *in_buf,
                         uint8_t *out_buf, uint32_t len);

/* tlv_framing.c exports */
extern uint32_t tlv_compute_tag(uint16_t msg_type, const uint8_t *data, uint32_t len);
extern int32_t tlv_encode_encrypted(const struct CryptoCtx *ctx,
                                    const struct TlvFrame *frame,
                                    uint8_t wire[TLV_WIRE_CAPACITY],
                                    uint32_t *wire_len);
extern int32_t tlv_decode_encrypted(const struct CryptoCtx *ctx,
                                    const uint8_t wire[TLV_WIRE_CAPACITY],
                                    uint32_t wire_len,
                                    struct TlvFrame *out_frame);

#endif
