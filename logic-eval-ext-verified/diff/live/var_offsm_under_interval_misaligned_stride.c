struct S6 { char c[6]; };
int ia[16] = {7, 7, 7};   /* ia[3..15] == 0 */

int main(void) {
  struct S6 *s = (struct S6 *)ia;
  /* Reads an int at byte offsets 6, 12, ..., 54: none of them reads 7. */
  /*@ check k1: \subset(ia[0], *(int *)&s[1 .. 9]); */
  /*@ check k0: \subset(ia[0], *(int *)&s[0 .. 9]); */
  return 0;
}
