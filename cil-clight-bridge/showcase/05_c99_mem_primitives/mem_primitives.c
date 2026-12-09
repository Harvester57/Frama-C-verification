/* Showcase 05: Verified C99 memory primitives (fc_memset, fc_memmove,
   fc_memcmp, fc_strnlen) with ACSL contracts verified by Eva + WP (--wp). */
#include <stdint.h>

/*@ terminates \true; exits \false; assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helper verified by both WP and Rocq CertifiedEvaChecker */
/*@
  requires 0 <= n <= 1024;
  requires 0 <= offset <= 1024;
  terminates \true;
  assigns \nothing;
  ensures \result == offset + n;
*/
int32_t mem_span_end(int32_t offset, int32_t n) {
  int32_t end_pos = offset + n;
  return end_pos;
}

/*@
  requires 0 <= n <= 64;
  requires \valid(dst + (0 .. n - 1));
  terminates \true;
  assigns dst[0 .. n - 1];
  ensures \forall integer k; 0 <= k < n ==> dst[k] == val;
*/
void fc_memset(uint8_t *dst, uint8_t val, int32_t n) {
  int32_t i;
  /*@
    loop invariant 0 <= i <= n;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == val;
    loop assigns i, dst[0 .. n - 1];
    loop variant n - i;
  */
  for (i = 0; i < n; i = i + 1) {
    dst[i] = val;
  }
}

/*@
  requires 0 <= n <= 64;
  requires \valid(buf + (0 .. 63));
  requires 0 <= dst_off && dst_off + n <= 64;
  requires 0 <= src_off && src_off + n <= 64;
  terminates \true;
  assigns buf[dst_off .. dst_off + n - 1];
  ensures \forall integer k; 0 <= k < n ==> buf[dst_off + k] == \old(buf[src_off + k]);
*/
void fc_memmove_region(uint8_t *buf, int32_t dst_off, int32_t src_off, int32_t n) {
  int32_t i;
  if (dst_off < src_off) {
    /*@
      loop invariant 0 <= i <= n;
      loop invariant \forall integer k; 0 <= k < i ==> buf[dst_off + k] == \at(buf[src_off + k], Pre);
      loop invariant \forall integer k; dst_off + i <= k < 64 ==> buf[k] == \at(buf[k], Pre);
      loop assigns i, buf[dst_off .. dst_off + n - 1];
      loop variant n - i;
    */
    for (i = 0; i < n; i = i + 1) {
      buf[dst_off + i] = buf[src_off + i];
    }
  } else if (dst_off > src_off) {
    /*@
      loop invariant 0 <= i <= n;
      loop invariant \forall integer k; n - i <= k < n ==> buf[dst_off + k] == \at(buf[src_off + k], Pre);
      loop invariant \forall integer k; 0 <= k < dst_off + n - i ==> buf[k] == \at(buf[k], Pre);
      loop assigns i, buf[dst_off .. dst_off + n - 1];
      loop variant n - i;
    */
    for (i = 0; i < n; i = i + 1) {
      int32_t idx = n - 1 - i;
      buf[dst_off + idx] = buf[src_off + idx];
    }
  }
}

/*@
  requires 0 <= n <= 64;
  requires \valid_read(a + (0 .. n - 1));
  requires \valid_read(b + (0 .. n - 1));
  terminates \true;
  assigns \nothing;
  ensures \result == 0 <==> (\forall integer k; 0 <= k < n ==> a[k] == b[k]);
*/
int32_t fc_memcmp(const uint8_t *a, const uint8_t *b, int32_t n) {
  int32_t i;
  int32_t diff = 0;
  /*@
    loop invariant 0 <= i <= n;
    loop invariant diff == 0 ==> (\forall integer k; 0 <= k < i ==> a[k] == b[k]);
    loop invariant diff != 0 ==> (\exists integer k; 0 <= k < i && a[k] != b[k]);
    loop assigns i, diff;
    loop variant n - i;
  */
  for (i = 0; i < n; i = i + 1) {
    if (diff == 0) {
      int32_t ai = (int32_t)a[i];
      int32_t bi = (int32_t)b[i];
      if (ai != bi) {
        diff = ai - bi;
      }
    }
  }
  return diff;
}

/*@
  requires 0 <= max_len <= 64;
  requires \valid_read(s + (0 .. max_len - 1));
  terminates \true;
  assigns \nothing;
  ensures 0 <= \result <= max_len;
  ensures \forall integer k; 0 <= k < \result ==> s[k] != 0;
  ensures \result < max_len ==> s[\result] == 0;
*/
int32_t fc_strnlen(const uint8_t *s, int32_t max_len) {
  int32_t i = 0;
  /*@
    loop invariant 0 <= i <= max_len;
    loop invariant \forall integer k; 0 <= k < i ==> s[k] != 0;
    loop assigns i;
    loop variant max_len - i;
  */
  while (i < max_len) {
    int32_t ch = (int32_t)s[i];
    if (ch == 0) {
      break;
    }
    i = i + 1;
  }
  return i;
}

/*@
  terminates \true;
  assigns \nothing;
*/
void emit_hex32(uint32_t v) {
  int32_t shift;
  /*@
    loop invariant -4 <= shift <= 28;
    loop assigns shift;
    loop variant shift + 4;
  */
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

/*@ terminates \true; */
int main(void) {
  uint8_t buf[64];
  uint8_t ref[16];
  uint32_t digest = 0U;
  int32_t iter;
  int32_t i;
  int32_t status = 0;

  fc_memset(buf, 0U, 64);
  fc_memset(ref, 0x5AU, 16);
  int32_t end_span = mem_span_end(4, 16);
  if (end_span != 20) {
    status = 1;
  }

  /*@
    loop invariant 0 <= iter <= 20000;
    loop assigns iter, i, buf[0 .. 63], digest, status;
    loop variant 20000 - iter;
  */
  for (iter = 0; iter < 20000; iter = iter + 1) {
    fc_memset(buf, 0x22U, 32);
    /*@
      loop invariant 0 <= i <= 16;
      loop assigns i, buf[0 .. 15];
      loop variant 16 - i;
    */
    for (i = 0; i < 16; i = i + 1) {
      buf[i] = (uint8_t)(65 + ((i + iter) & 15));
    }
    buf[16] = 0U;
    int32_t slen = fc_strnlen(buf, 32);
    if (slen != 16) {
      status = 2;
    }
    /* Overlapping forward shift */
    fc_memmove_region(buf, 4, 0, 16);
    /* Overlapping backward shift */
    fc_memmove_region(buf, 0, 4, 16);
    int32_t cmp_self = fc_memcmp(buf, buf, 16);
    if (cmp_self != 0) {
      status = 3;
    }
    int32_t cmp_ref = fc_memcmp(buf, ref, 16);
    digest = (digest * 31U) ^ (uint32_t)(slen + (cmp_ref & 255)) ^ (uint32_t)buf[iter & 15];
  }

  emit_hex32(digest);
  return status;
}
