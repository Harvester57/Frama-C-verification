/* GH #129 (package 199, case subset): check p1 \subset(ia[0], ia[1 .. 9])
   is reported Valid although ia[0] == 7 and ia[1 .. 9] == {65543, 0} on a
   little-endian target. p0 (range 0 .. 9) is true and serves as control.
   The write and both checks are the package case verbatim; the prints
   come after them. */
#include <stdio.h>

int ia[16] = {7, 7};

int main(void) {
  ((unsigned char *)ia)[6] = 1;
  /*@ check p1: \subset(ia[0], ia[1 .. 9]); */
  /*@ check p0: \subset(ia[0], ia[0 .. 9]); */
  int in1 = 0, in0 = 0;
  for (int i = 0; i <= 9; i++) {
    printf("ia[%d]=%d\n", i, ia[i]);
    if (ia[i] == ia[0]) {
      in0 = 1;
      if (i >= 1) in1 = 1;
    }
  }
  printf("p1: ia[0]=%d in {ia[1..9]} = %d\n", ia[0], in1);
  printf("p0: ia[0]=%d in {ia[0..9]} = %d\n", ia[0], in0);
  return 0;
}
