/* Benchmark 12 (cfloat/cmath): Embedded PID controller output deadband and saturation. */

/*@
  requires \is_finite(u);
  requires \is_finite(u_min) && \is_finite(u_max);
  requires u_min <= 0.0 <= u_max;
  terminates \true;
  assigns \nothing;
  ensures \is_finite(\result);
  ensures u_min <= \result <= u_max;
*/
double pid_output_clamp(double u, double u_min, double u_max) {
  if (u < u_min) {
    return u_min;
  }
  if (u > u_max) {
    return u_max;
  }
  return u;
}
