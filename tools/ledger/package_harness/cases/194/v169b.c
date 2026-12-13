/* #169 variant with a body that has no out-of-bounds access: the cell after
   p->a is written as p[1].a[0] (an element of the next struct of an array of
   two structs). The logic terms s1.a[2] / s2.a[2] are the same as in the
   package reproducer. */
struct S { int a[2]; };

/*@ requires \valid(p + (0..1));
    assigns p[1].a[0];
    ensures \false;
*/
void f(struct S *p) {
  struct S s1 = *p;
  p[1].a[0] = p[1].a[0] + 1;
  struct S s2 = *p;
  /*@ assert X: s1.a[2] == s2.a[2] - 1; */
  /*@ assert Y: s1 == s2; */
}
