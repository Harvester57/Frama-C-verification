/* Reproducer: wp/Cfloat.ml collapses -0.0f to +0.0f, proving 1.0f / (-0.0f) == +inf
 * (IEEE-754 ground truth is -inf). */
/*@ ensures \is_plus_infinity(\result); */
float f(void) {
    return 1.0f / (-0.0f);
}
