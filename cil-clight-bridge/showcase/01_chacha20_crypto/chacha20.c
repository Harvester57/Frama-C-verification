/* Showcase 01: RFC 8439 ChaCha20 block and quarter-round cryptographic core.
   Exercises bitwise operations, 32-bit rotations, constant-time ARX rounds,
   bounded array indexing, and RFC 8439 Section 2.3.2 official test vector. */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t chacha_round_budget(int32_t double_rounds) {
  int32_t single_rounds = double_rounds + double_rounds;
  int32_t quarter_ops = single_rounds * 4;
  return quarter_ops;
}

uint32_t rotl32(uint32_t v, uint32_t n) {
  uint32_t l = v << n;
  uint32_t r = v >> (32U - n);
  return l | r;
}

void quarter_round(uint32_t s[16], uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
  s[a] = s[a] + s[b];
  s[d] = rotl32(s[d] ^ s[a], 16U);
  s[c] = s[c] + s[d];
  s[b] = rotl32(s[b] ^ s[c], 12U);
  s[a] = s[a] + s[b];
  s[d] = rotl32(s[d] ^ s[a], 8U);
  s[c] = s[c] + s[d];
  s[b] = rotl32(s[b] ^ s[c], 7U);
}

void chacha20_block(const uint32_t key[8], uint32_t counter,
                    const uint32_t nonce[3], uint32_t out[16]) {
  uint32_t st[16];
  uint32_t ws[16];
  int32_t i;

  st[0] = 0x61707865U;
  st[1] = 0x3320646eU;
  st[2] = 0x79622d32U;
  st[3] = 0x6b206574U;
  for (i = 0; i < 8; i = i + 1) {
    st[4 + i] = key[i];
  }
  st[12] = counter;
  st[13] = nonce[0];
  st[14] = nonce[1];
  st[15] = nonce[2];

  for (i = 0; i < 16; i = i + 1) {
    ws[i] = st[i];
  }

  for (i = 0; i < 10; i = i + 1) {
    quarter_round(ws, 0U, 4U, 8U, 12U);
    quarter_round(ws, 1U, 5U, 9U, 13U);
    quarter_round(ws, 2U, 6U, 10U, 14U);
    quarter_round(ws, 3U, 7U, 11U, 15U);
    quarter_round(ws, 0U, 5U, 10U, 15U);
    quarter_round(ws, 1U, 6U, 11U, 12U);
    quarter_round(ws, 2U, 7U, 8U, 13U);
    quarter_round(ws, 3U, 4U, 9U, 14U);
  }

  for (i = 0; i < 16; i = i + 1) {
    out[i] = ws[i] + st[i];
  }
}

void emit_hex32(uint32_t v) {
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

static const uint32_t rfc_key[8] = {
  0x03020100U, 0x07060504U, 0x0b0a0908U, 0x0f0e0d0cU,
  0x13121110U, 0x17161514U, 0x1b1a1918U, 0x1f1e1d1cU
};

static const uint32_t rfc_nonce[3] = {
  0x09000000U, 0x4a000000U, 0x00000000U
};

int main(void) {
  /* RFC 8439 Section 2.3.2 expected first & last output words for counter=1 */
  uint32_t out[16];
  uint32_t digest = 0U;
  int32_t iter;
  int32_t i;
  int32_t budget = chacha_round_budget(10);
  int32_t status = 0;

  chacha20_block(rfc_key, 1U, rfc_nonce, out);
  if (out[0] != 0xe4e7f110U) {
    status = 1;
  }
  if (out[15] != 0x4e3c50a2U) {
    status = 2;
  }
  if (budget != 80) {
    status = 3;
  }

  for (iter = 0; iter < 5000; iter = iter + 1) {
    chacha20_block(rfc_key, (uint32_t)(iter + 1), rfc_nonce, out);
    for (i = 0; i < 16; i = i + 1) {
      digest = (digest ^ out[i]) + (uint32_t)i;
    }
  }
  emit_hex32(digest);
  return status;
}
