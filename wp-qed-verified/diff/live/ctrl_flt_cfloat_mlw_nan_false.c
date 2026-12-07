/* Control: widening finite 2.0f to double is genuinely non-NaN and finite. */
/*@ requires x == 2.0f;
    ensures !\is_NaN(\result) && \is_finite(\result);
*/
double f(float x) {
    return (double)x;
}
