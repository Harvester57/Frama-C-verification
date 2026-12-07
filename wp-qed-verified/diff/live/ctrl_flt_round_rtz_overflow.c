/* Control: under \NearestEven, 2^128 genuinely overflows to +inf. */
/*@ lemma ok_rne_overflow: \is_plus_infinity(\round_float(\NearestEven, 0x1p128)); */
