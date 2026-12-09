#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "__fc_builtin.h"

#include "mbedtls/aes.h"
#include "mbedtls/sha256.h"
#include "mbedtls/sha512.h"
#include "mbedtls/chacha20.h"
#include "mbedtls/poly1305.h"
#include "mbedtls/chachapoly.h"
#include "mbedtls/asn1.h"
#include "mbedtls/bignum.h"
#include "mbedtls/constant_time.h"

/*@
  requires len <= 64;
  requires \valid_read(a + (0 .. len - 1));
  requires \valid_read(b + (0 .. len - 1));
  assigns \nothing;
  ensures \result == 0 || \result == 1;
*/
static int wrapper_ct_eq(const unsigned char *a, const unsigned char *b, size_t len) {
  unsigned int diff = 0;
  size_t i;
  /*@
    loop invariant 0 <= i <= len;
    loop assigns i, diff;
    loop variant len - i;
  */
  for (i = 0; i < len; i++) {
    diff |= (unsigned int)(a[i] ^ b[i]);
  }
  return (diff == 0) ? 1 : 0;
}

static int run_aes_bench(const unsigned char key[16], const unsigned char in[16]) {
  mbedtls_aes_context enc, dec;
  unsigned char ct[16], pt[16];
  int rc = 0;

  mbedtls_aes_init(&enc);
  mbedtls_aes_init(&dec);
  rc |= mbedtls_aes_setkey_enc(&enc, key, 128);
  rc |= mbedtls_aes_setkey_dec(&dec, key, 128);
  rc |= mbedtls_aes_crypt_ecb(&enc, MBEDTLS_AES_ENCRYPT, in, ct);
  rc |= mbedtls_aes_crypt_ecb(&dec, MBEDTLS_AES_DECRYPT, ct, pt);
  mbedtls_aes_free(&enc);
  mbedtls_aes_free(&dec);
  return rc | (1 - wrapper_ct_eq(in, pt, 16));
}

static int run_hash_bench(const unsigned char *msg, size_t len) {
  unsigned char d256[32];
  unsigned char d512[64];
  int rc = 0;
  rc |= mbedtls_sha256(msg, len, d256, 0);
  rc |= mbedtls_sha512(msg, len, d512, 0);
  return rc | (int)(d256[0] ^ d512[0]);
}

static int run_chachapoly_bench(const unsigned char key[32],
                                const unsigned char nonce[12],
                                const unsigned char *msg, size_t len) {
  mbedtls_chachapoly_context ctx;
  unsigned char ct[32];
  unsigned char pt[32];
  unsigned char tag[16];
  unsigned char aad[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  int rc = 0;

  if (len > sizeof(ct)) {
    return -1;
  }
  mbedtls_chachapoly_init(&ctx);
  rc |= mbedtls_chachapoly_setkey(&ctx, key);
  rc |= mbedtls_chachapoly_encrypt_and_tag(&ctx, len, nonce, aad, sizeof(aad),
                                           msg, ct, tag);
  rc |= mbedtls_chachapoly_auth_decrypt(&ctx, len, nonce, aad, sizeof(aad),
                                        tag, ct, pt);
  mbedtls_chachapoly_free(&ctx);
  return rc;
}

static int run_asn1_and_mpi_bench(void) {
  unsigned char der[16];
  unsigned char *p;
  const unsigned char *end;
  size_t len = 0;
  int val = 0;
  int rc = 0;

  Frama_C_make_unknown((char *)der, sizeof(der));
  der[0] = 0x30;
  der[1] = 0x06;
  der[2] = 0x02;
  der[3] = 0x01;
  der[4] = (unsigned char)Frama_C_interval(0, 127);
  der[5] = 0x02;
  der[6] = 0x01;
  der[7] = (unsigned char)Frama_C_interval(0, 127);

  p = der;
  end = der + 8;
  if (mbedtls_asn1_get_tag(&p, end, &len,
                           MBEDTLS_ASN1_CONSTRUCTED | MBEDTLS_ASN1_SEQUENCE) == 0) {
    rc |= mbedtls_asn1_get_int(&p, end, &val);
  }

  mbedtls_mpi a, b, c;
  mbedtls_mpi_init(&a);
  mbedtls_mpi_init(&b);
  mbedtls_mpi_init(&c);
  rc |= mbedtls_mpi_lset(&a, Frama_C_interval(1, 1000));
  rc |= mbedtls_mpi_lset(&b, Frama_C_interval(1, 1000));
  rc |= mbedtls_mpi_add_mpi(&c, &a, &b);
  rc |= mbedtls_mpi_mul_mpi(&c, &a, &b);
  rc |= mbedtls_mpi_cmp_mpi(&c, &a);
  mbedtls_mpi_free(&a);
  mbedtls_mpi_free(&b);
  mbedtls_mpi_free(&c);

  return rc ^ val;
}

int main(void) {
  unsigned char key32[32];
  unsigned char nonce[12];
  unsigned char msg[16];
  int rc = 0;

  Frama_C_make_unknown((char *)key32, sizeof(key32));
  Frama_C_make_unknown((char *)nonce, sizeof(nonce));
  Frama_C_make_unknown((char *)msg, sizeof(msg));

  rc |= run_aes_bench(key32, msg);
  rc |= run_hash_bench(msg, sizeof(msg));
  rc |= run_chachapoly_bench(key32, nonce, msg, sizeof(msg));
  rc |= run_asn1_and_mpi_bench();
  return rc;
}
