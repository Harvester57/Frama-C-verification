/* Control: casting 1.5 (well inside FLT_MAX) to float is finite. */
/*@ ensures \is_finite(\result); */
float f(void) {
    double d = 1.5;
    return (float)d;
}
