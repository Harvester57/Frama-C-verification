/* Reproducer: wp/Cfloat.ml float_of_real(real_of_float(x)) -> x drops -0.0f vs +0.0f distinction. */
/*@ lemma neg_zero_through_real:
      \forall float x, y;
        x == 0.0f && \sign(x) == \Negative &&
        y == 0.0f && \sign(y) == \Positive ==>
        \sign((float)((real)x)) != \sign((float)((real)y));
*/
