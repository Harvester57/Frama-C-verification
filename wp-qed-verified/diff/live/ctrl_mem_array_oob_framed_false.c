/* Control: writing a separated pointer preserves in-bounds struct array fields. */
struct S { int a[2]; };
/*@ requires \valid(p) && \valid(q) && \separated(p, q);
    requires p->a[1] == 7;
    ensures \result == 7;
*/
int f(struct S *p, int *q) {
    *q = 99;
    struct S s = *p;
    return s.a[1];
}
