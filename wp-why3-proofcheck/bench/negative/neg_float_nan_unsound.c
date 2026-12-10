/* Negative Case 03: Unsound NaN real-value contract exercising issue #441 fix.
   Under the buggy upstream cfloat.mlw (unguarded real_0_is_zero_f64), WP could
   wrongly conclude (real)NaN != 0.0. Under the verified canonical cfloat.mlw
   with the is_finite_f64 guard, this postcondition is unprovable and MUST be rejected. */

/*@
  requires \is_NaN(x);
  terminates \true;
  assigns \nothing;
  ensures ((real)x) != 0.0;
*/
double neg_float_nan_unsound(double x) {
  return x;
}
