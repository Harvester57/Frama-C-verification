/* Control: two positive zeros have equal real value and identical \Positive sign. */
/*@ requires x == 0.0f && \sign(x) == \Positive;
    ensures \sign((double)x) == \Positive;
*/
double f(float x) {
    return (double)x;
}
