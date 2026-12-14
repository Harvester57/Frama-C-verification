/* #158: the x = -2 instance of bad_lsl_cmp, its negation, and the values.
   check lemmas are not used as hypotheses of later goals. */
/*@ check lemma inst_m2: ((1 | -2) << 1) <= ((1 | -2) << 2); */
/*@ check lemma inst_m2_neg: ((1 | -2) << 1) > ((1 | -2) << 2); */
/*@ check lemma inst_values:
      (1 | -2) == -1 && ((1 | -2) << 1) == -2 && ((1 | -2) << 2) == -4; */
