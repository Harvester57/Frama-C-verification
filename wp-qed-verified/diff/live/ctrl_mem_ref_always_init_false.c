/* Control: Typed+ref with valid initialized pointer verifies normal update. */
/*@ requires \valid(p) && \initialized(p);
    assigns *p;
    ensures *p == 1;
*/
void f(int *p) {
    *p = 1;
}
