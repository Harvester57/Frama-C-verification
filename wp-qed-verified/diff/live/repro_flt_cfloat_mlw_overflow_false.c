/* Reproducer: cfloat.mlw to_f32_plus_infinity triggers on x > FLT_MAX (0x1.fffffe8p127),
 * contradicting f64_to_f32 which rounds to finite FLT_MAX under RNE, proving \false. */
/*@ ensures \false; */
float f(void) {
    double d = 0x1.fffffe8p127;
    float r = (float)d;
    /*@ assert \is_finite(r); */
    /*@ assert (real)d > 0x1.fffffep127; */
    /*@ assert \is_plus_infinity(r); */
    return r;
}
