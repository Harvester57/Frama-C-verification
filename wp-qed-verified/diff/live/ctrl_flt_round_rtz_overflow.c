/* Control: under \NearestEven, 2^128 genuinely overflows to +inf.
 * 2^128 is written in decimal, as in the reproducer. */
/*@ lemma ok_rne_overflow: \is_plus_infinity(\round_float(\NearestEven, 340282366920938463463374607431768211456.0)); */
