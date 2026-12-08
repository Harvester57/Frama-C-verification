/* bug_packed_zero_width_bitfield_layout: in a packed structure, gcc and
   clang place a bit-field at the next bit, and still pad a zero-width
   bit-field up to the alignment of its declared type (the x86_64 System V
   layout of the compilers that the gcc_x86_64 machdep models).
   Cil.offsetOfFieldAcc_GCC aligns bit-fields with bytesAlignOfField, which
   is 1 for every member of a packed structure: the zero-width bit-field
   only pads to a byte, and a bit-field that would span more bytes than its
   type is moved to the next byte.
   gcc and clang: sz1 = 5, ob1 = 4, sz2 = 9, ob2 = 8, sz3 = 5, byte1 = 0
   (byte 1 of g1 is padding, not b), c3 = 3 (bits 38-39 of P3 hold c);
   Frama-C: sz1 = 2, ob1 = 1, sz2 = 2, ob2 = 1, sz3 = 6, byte1 = 7, c3 = 0. */
#include <stddef.h>
#include <string.h>
#include "show.h"
struct __attribute__((packed)) P1 { char a; int : 0; char b; };
struct __attribute__((packed)) P2 { char a : 3; long long : 0; char b; };
struct __attribute__((packed)) P3 { unsigned char a : 7; unsigned b : 31; unsigned char c : 2; };
struct P1 g1;
struct P3 g3;
int main(void)
{
  unsigned char top;
  g1.b = 7;
  g3.c = 3;
  memcpy(&top, (unsigned char *)&g3 + 4, 1);
  SHOW(sz1, sizeof(struct P1));
  SHOW(ob1, offsetof(struct P1, b));
  SHOW(sz2, sizeof(struct P2));
  SHOW(ob2, offsetof(struct P2, b));
  SHOW(sz3, sizeof(struct P3));
  SHOW(byte1, ((unsigned char *)&g1)[1]);
  SHOW(c3, top >> 6);
  return 0;
}
