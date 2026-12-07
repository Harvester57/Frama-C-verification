/* Reproducer: cfloat.mlw f32_to_f64 equates to_f64(of_f32(-0.0f)) == to_f64(of_f32(+0.0f))
 * via real value 0.0, contradicting distinct signs and proving \false. */
/*@ requires x == 0.0f && \sign(x) == \Negative;
    requires y == 0.0f && \sign(y) == \Positive;
    ensures \false;
*/
void f(float x, float y) {
    double dx = (double)x;
    double dy = (double)y;
    /*@ assert (real)x == (real)y; */
    /*@ assert \sign(dx) == \Negative && \sign(dy) == \Positive; */
}
