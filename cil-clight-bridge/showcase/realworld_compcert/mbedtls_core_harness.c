/* Deterministic ISO C99 entry harness for Mbed TLS v3.6.2 core crypto + ASN.1.
 * Pairs with verbatim /home/opam/corpus/mbedtls/library/*.c TUs.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "mbedtls/aes.h"
#include "mbedtls/sha256.h"
#include "mbedtls/sha512.h"
#include "mbedtls/chacha20.h"
#include "mbedtls/poly1305.h"
#include "mbedtls/chachapoly.h"
#include "mbedtls/asn1.h"
#include "mbedtls/constant_time.h"

int main(void) {
    unsigned char key32[32];
    unsigned char nonce[12];
    unsigned char msg[16];
    unsigned char ct[16];
    unsigned char pt[16];
    unsigned char tag[16];
    unsigned char aad[8] = { 1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U };
    unsigned char d256[32];
    unsigned char d512[64];
    unsigned char der[8] = { 0x30U, 0x06U, 0x02U, 0x01U, 0x2AU, 0x02U, 0x01U, 0x07U };
    unsigned char *p;
    const unsigned char *end;
    size_t len = 0U;
    int val = 0;
    size_t i;
    int rc = 0;
    mbedtls_aes_context enc;
    mbedtls_aes_context dec;
    mbedtls_chachapoly_context cp;

    for (i = 0U; i < sizeof(key32); i++) {
        key32[i] = (unsigned char)(0x10U + i);
    }
    for (i = 0U; i < sizeof(nonce); i++) {
        nonce[i] = (unsigned char)(0x80U + i);
    }
    for (i = 0U; i < sizeof(msg); i++) {
        msg[i] = (unsigned char)(0x41U + i);
    }

    mbedtls_aes_init(&enc);
    mbedtls_aes_init(&dec);
    rc |= mbedtls_aes_setkey_enc(&enc, key32, 128U);
    rc |= mbedtls_aes_setkey_dec(&dec, key32, 128U);
    rc |= mbedtls_aes_crypt_ecb(&enc, MBEDTLS_AES_ENCRYPT, msg, ct);
    rc |= mbedtls_aes_crypt_ecb(&dec, MBEDTLS_AES_DECRYPT, ct, pt);
    mbedtls_aes_free(&enc);
    mbedtls_aes_free(&dec);
    if (memcmp(msg, pt, sizeof(msg)) != 0) {
        rc |= 1;
    }

    rc |= mbedtls_sha256(msg, sizeof(msg), d256, 0);
    rc |= mbedtls_sha512(msg, sizeof(msg), d512, 0);

    mbedtls_chachapoly_init(&cp);
    rc |= mbedtls_chachapoly_setkey(&cp, key32);
    rc |= mbedtls_chachapoly_encrypt_and_tag(&cp, sizeof(msg), nonce, aad, sizeof(aad), msg, ct, tag);
    rc |= mbedtls_chachapoly_auth_decrypt(&cp, sizeof(msg), nonce, aad, sizeof(aad), tag, ct, pt);
    mbedtls_chachapoly_free(&cp);
    if (memcmp(msg, pt, sizeof(msg)) != 0) {
        rc |= 2;
    }

    p = der;
    end = der + sizeof(der);
    if (mbedtls_asn1_get_tag(&p, end, &len, MBEDTLS_ASN1_CONSTRUCTED | MBEDTLS_ASN1_SEQUENCE) != 0) {
        rc |= 4;
    } else {
        rc |= mbedtls_asn1_get_int(&p, end, &val);
        if (val != 42) {
            rc |= 8;
        }
    }
    return rc;
}
