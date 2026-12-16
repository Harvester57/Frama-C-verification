/* Deterministic ISO C99 entry harness for TweetNaCl 20140427 cryptographic library.
 * Pairs with verbatim /home/opam/corpus/tweetnacl/tweetnacl.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "tweetnacl.h"

void randombytes(unsigned char *x, unsigned long long xlen) {
    unsigned long long i;
    unsigned int s = 0x12345678U;
    for (i = 0ULL; i < xlen; i++) {
        s = s * 1664525U + 1013904223U;
        x[i] = (unsigned char)((s >> 16) & 0xFFU);
    }
}

int main(void) {
    unsigned char key[crypto_secretbox_KEYBYTES];
    unsigned char nonce[crypto_secretbox_NONCEBYTES];
    unsigned char msg[crypto_secretbox_ZEROBYTES + 16];
    unsigned char ct[crypto_secretbox_ZEROBYTES + 16];
    unsigned char pt[crypto_secretbox_ZEROBYTES + 16];
    unsigned char hash_out[crypto_hash_BYTES];
    unsigned char auth_out[crypto_onetimeauth_BYTES];
    unsigned char stream_out[32];
    int rc = 0;

    randombytes(key, (unsigned long long)sizeof(key));
    randombytes(nonce, (unsigned long long)sizeof(nonce));
    memset(msg, 0, crypto_secretbox_ZEROBYTES);
    randombytes(msg + crypto_secretbox_ZEROBYTES, 16ULL);

    rc |= crypto_hash(hash_out, msg + crypto_secretbox_ZEROBYTES, 16ULL);
    rc |= crypto_onetimeauth(auth_out, msg + crypto_secretbox_ZEROBYTES, 16ULL, key);
    rc |= crypto_onetimeauth_verify(auth_out, msg + crypto_secretbox_ZEROBYTES, 16ULL, key);
    rc |= crypto_stream(stream_out, (unsigned long long)sizeof(stream_out), nonce, key);
    rc |= crypto_secretbox(ct, msg, (unsigned long long)sizeof(msg), nonce, key);
    rc |= crypto_secretbox_open(pt, ct, (unsigned long long)sizeof(ct), nonce, key);
    if (memcmp(msg + crypto_secretbox_ZEROBYTES, pt + crypto_secretbox_ZEROBYTES, 16U) != 0) {
        rc |= 1;
    }
    return rc;
}
