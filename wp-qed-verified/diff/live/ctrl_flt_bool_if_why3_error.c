/* Control: explicit comparison x != 0.0f emits well-typed Why3 and verifies cleanly. */
/*@ requires x == 0.0f && \sign(x) == \Negative;
    ensures \result == 0;
*/
int f(float x) {
    if (x != 0.0f) return 1;
    return 0;
}
