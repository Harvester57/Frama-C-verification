/* Control: for finite strictly positive x, (float)((real)x) == x is valid. */
/*@ lemma ok_pos_round_of_real:
      \forall float x;
        \is_finite(x) && x > 0.0f ==> (float)((real)x) == x;
*/
