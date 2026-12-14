/* GH #7 (package 109, case isotropic): the weak write of 0 to
   u8.bytes[2u * idx], idx in [0..250] (251 offsets, more than the default
   plevel of 200), goes through Offsetmap.update_itv_with_rem, which skips
   topification: Eva keeps the 8-bit field b (bits 4..11, 0xff) in {0; 255}
   and the 7-bit field b (bits 4..10, 0x7f) in {0; 127}, and reports both
   assertions Valid. The run reads k == 0 (a volatile, which Eva takes as any
   value), so the write clears bits 0..7 and the fields read 0xf0 (240) and
   0x70 (112). Bit-field allocation is implementation-defined (C11 6.7.2.1p11);
   gcc and clang on x86_64 allocate from the low-order bit. The unions, the
   writes, the assertions and the return are the package case verbatim; the
   prints come after the assertions. */
#include <stdint.h>
#include <stdio.h>

struct S8 {
  unsigned int a : 4;
  unsigned int b : 8;
  unsigned int c : 4;
};

struct S7 {
  unsigned int a : 4;
  unsigned int b : 7;
  unsigned int c : 5;
};

volatile unsigned int k;

int main(void) {
  union {
    struct S8 s;
    uint8_t bytes[512];
  } u8 = { .bytes = {0} };
  u8.s.b = 0xffu;
  unsigned int idx = k;
  if (idx <= 250u) {
    u8.bytes[2u * idx] = 0;
  }
  unsigned int v8 = u8.s.b;
  /*@ assert v8 == 0u || v8 == 255u; */

  union {
    struct S7 s;
    uint8_t bytes[512];
  } u7 = { .bytes = {0} };
  u7.s.b = 0x7fu;
  if (idx <= 250u) {
    u7.bytes[2u * idx] = 0;
  }
  unsigned int v7 = u7.s.b;
  /*@ assert v7 == 0u || v7 == 127u; */

  printf("idx=%u v8=%u (v8 == 0 || v8 == 255)=%d\n", idx, v8, v8 == 0u || v8 == 255u);
  printf("idx=%u v7=%u (v7 == 0 || v7 == 127)=%d\n", idx, v7, v7 == 0u || v7 == 127u);
  return (v8 == 240u && v7 == 112u) ? 0 : 1;
}
