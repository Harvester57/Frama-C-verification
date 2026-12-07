/* Control: 1.0f / ((1.0f) * 0.0f) is genuinely +inf in IEEE-754. */
/*@ ensures \is_plus_infinity(\result); */
float f(void) {
    return 1.0f / ((1.0f) * 0.0f);
}
