/* Control: 1D array copy inside struct preserves element index accurately. */
struct S1 { int a[4]; };
/*@ requires \valid(p);
    requires p->a[1] == 1 && p->a[2] == 2;
    ensures \result == 1;
*/
int f(struct S1 *p) {
    struct S1 s = *p;
    return s.a[1];
}
