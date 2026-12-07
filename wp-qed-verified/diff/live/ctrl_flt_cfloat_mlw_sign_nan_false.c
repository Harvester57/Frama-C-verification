/* Control: strictly positive finite float genuinely has \Positive sign. */
/*@ requires \is_finite(x) && x > 0.0f;
    ensures \sign(x) == \Positive;
*/
void f(float x) {
}
