/* Real-World Module 06: TweetNaCl (version 20140427, verbatim lines 1-169 of tweetnacl.c).
   Exercises Salsa20/HSalsa20 core, XSalsa20 stream cipher, and constant-time
   crypto_verify_16 / crypto_verify_32 through fc-certc. */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

#include "tweetnacl_salsa20_core.c"

static void emit_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

int main(void) {
  u8 key[32];
  u8 nonce[24];
  u8 cconst[16];
  u8 out_s20[64];
  u8 out_hs20[32];
  u8 msg[80];
  u8 ct[80];
  u8 pt[80];
  u8 ks[80];
  int i;
  uint32_t digest = 0U;
  int status = 0;

  for (i = 0; i < 32; i = i + 1) {
    key[i] = (u8)(i * 3 + 1);
  }
  for (i = 0; i < 24; i = i + 1) {
    nonce[i] = (u8)(i + 16);
  }
  for (i = 0; i < 16; i = i + 1) {
    cconst[i] = (u8)(i * 5 + 3);
  }
  for (i = 0; i < 80; i = i + 1) {
    msg[i] = (u8)(i * 7 + 5);
  }

  crypto_core_salsa20(out_s20, nonce, key, cconst);
  crypto_core_hsalsa20(out_hs20, nonce, key, cconst);
  crypto_stream(ks, 80ULL, nonce, key);
  crypto_stream_xor(ct, msg, 80ULL, nonce, key);
  crypto_stream_xor(pt, ct, 80ULL, nonce, key);

  if (crypto_verify_16(pt, msg) != 0) {
    status = 1;
  }
  if (crypto_verify_32(pt + 32, msg + 32) != 0) {
    status = 2;
  }
  if (dl64(out_s20) == 0ULL) {
    status = 3;
  }
  ts64(out_hs20, dl64(out_s20));

  for (i = 0; i < 64; i = i + 1) {
    digest = (digest * 33U) ^ (uint32_t)out_s20[i];
  }
  for (i = 0; i < 32; i = i + 1) {
    digest = (digest * 33U) ^ (uint32_t)out_hs20[i];
  }
  for (i = 0; i < 80; i = i + 1) {
    digest = (digest * 33U) ^ (uint32_t)ct[i] ^ (uint32_t)ks[i];
  }

  emit_hex32(digest);
  return status;
}
