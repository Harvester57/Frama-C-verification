/* Benchmark 10 (cfloat): Finite IEEE-754 float32 clamping into [-1.0f, 1.0f]. */

/*@
  requires \is_finite(x);
  terminates \true;
  assigns \nothing;
  ensures \is_finite(\result);
  ensures -1.0 <= \result <= 1.0;
*/
float float_clamp_finite(float x) {
  if (x < -1.0f) {
    return -1.0f;
  }
  if (x > 1.0f) {
    return 1.0f;
  }
  return x;
}
