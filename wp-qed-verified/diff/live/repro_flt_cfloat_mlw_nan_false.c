/* Reproducer: cfloat.mlw total axioms on to_f64(of_f32(x)) force the result to be
 * finite or infinite, wrongly proving !(is_NaN((double)x)) when x is NaN. */
/*@ requires \is_NaN(x);
    ensures !\is_NaN(\result);
*/
double f(float x) {
    return (double)x;
}
