/* Reproducer: cfloat.mlw 2-constructor sign type (Positive | Negative)
 * contradicts NaN having neither sign, proving \false. */
/*@ requires \is_NaN(x);
    ensures \false;
*/
void f(float x) {
    /*@ assert \sign(x) == \Positive || \sign(x) == \Negative; */
}
