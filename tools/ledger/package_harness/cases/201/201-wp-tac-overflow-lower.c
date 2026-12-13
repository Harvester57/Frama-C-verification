/* Each lemma is proved with the Wp.overflow tactic applied on its cast. */

/* False: (unsigned long long)(-1) is 2^64 - 1. */
/*@ check lemma bad_u64:
      \forall integer v; -10 <= v < 0 ==> (unsigned long long) v < 100; */

/* False: (signed char)(-129) is 127. */
/*@ check lemma bad_s8:
      \forall integer v; -200 <= v < -128 ==> (signed char) v < -128; */

/* True: the Lower case wraps around once. */
/*@ check lemma wrap_u64:
      \forall integer v; -10 <= v < 0 ==>
        (unsigned long long) v == v + 18446744073709551616; */
/*@ check lemma wrap_s8:
      \forall integer v; -200 <= v < -128 ==> (signed char) v == v + 256; */

/* True: v - min is a multiple of the range length, the value is min. */
/*@ check lemma multiple_s8:
      \forall integer v;
        v < -128 && (v + 128) % 256 == 0 ==> (signed char) v == -128; */
/*@ check lemma multiple_u8:
      \forall integer v; v < 0 && v % 256 == 0 ==> (unsigned char) v == 0; */
