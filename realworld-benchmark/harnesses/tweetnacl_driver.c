#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "__fc_builtin.h"
#include "tweetnacl.h"

/*@
  requires xlen == 0 || \valid(x + (0 .. xlen - 1));
  assigns x[0 .. xlen - 1] \from \nothing;
*/
void randombytes(unsigned char *x, unsigned long long xlen) {
  unsigned long long i;
  for (i = 0; i < xlen; i++) {
    x[i] = (unsigned char)Frama_C_interval(0, 255);
  }
}

/*@
  requires \valid_read(a + (0 .. n - 1));
  requires \valid_read(b + (0 .. n - 1));
  requires n <= 64;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
*/
static int ct_verify_buf(const unsigned char *a, const unsigned char *b, size_t n) {
  unsigned int d = 0;
  size_t i;
  /*@
    loop invariant 0 <= i <= n;
    loop assigns i, d;
    loop variant n - i;
  */
  for (i = 0; i < n; i++) {
    d |= (unsigned int)(a[i] ^ b[i]);
  }
  return (d == 0) ? 0 : -1;
}

/*@
  requires \valid(out + (0 .. 31));
  requires \valid_read(in + (0 .. 31));
  requires \separated(out + (0 .. 31), in + (0 .. 31));
  assigns out[0 .. 31] \from in[0 .. 31];
  ensures \forall integer k; 0 <= k < 32 ==> out[k] == (unsigned char)(in[k] ^ 0x5Au);
*/
static void xor_mask32(unsigned char out[32], const unsigned char in[32]) {
  size_t i;
  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer k; 0 <= k < i ==> out[k] == (unsigned char)(in[k] ^ 0x5Au);
    loop assigns i, out[0 .. 31];
    loop variant 32 - i;
  */
  for (i = 0; i < 32; i++) {
    out[i] = (unsigned char)(in[i] ^ 0x5Au);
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
  unsigned char masked[32];
  int rc = 0;

  randombytes(key, sizeof(key));
  randombytes(nonce, sizeof(nonce));
  memset(msg, 0, crypto_secretbox_ZEROBYTES);
  randombytes(msg + crypto_secretbox_ZEROBYTES, 16);

  rc |= crypto_hash(hash_out, msg + crypto_secretbox_ZEROBYTES, 16);
  rc |= crypto_onetimeauth(auth_out, msg + crypto_secretbox_ZEROBYTES, 16, key);
  rc |= crypto_onetimeauth_verify(auth_out, msg + crypto_secretbox_ZEROBYTES, 16, key);
  rc |= crypto_stream(stream_out, sizeof(stream_out), nonce, key);
  rc |= crypto_secretbox(ct, msg, sizeof(msg), nonce, key);
  rc |= crypto_secretbox_open(pt, ct, sizeof(ct), nonce, key);

  xor_mask32(masked, key);
  rc |= ct_verify_buf(msg + crypto_secretbox_ZEROBYTES,
                      pt + crypto_secretbox_ZEROBYTES, 16);
  return rc;
}
