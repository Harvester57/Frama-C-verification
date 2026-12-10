/* Benchmark 11 (cfloat): Finite IEEE-754 float64 range saturation and sign preservation. */

/*@
  requires \is_finite(x);
  requires -1000.0 <= x <= 1000.0;
  terminates \true;
  assigns \nothing;
  ensures \is_finite(\result);
  ensures 0.0 <= \result <= 100.0;
*/
double double_clamp_unit100(double x) {
  if (x < 0.0) {
    return 0.0;
  }
  if (x > 100.0) {
    return 100.0;
  }
  return x;
}
