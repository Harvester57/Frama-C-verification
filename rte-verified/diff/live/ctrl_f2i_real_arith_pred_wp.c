/*@ requires a == 2147483520.0f;
    requires \is_finite(\add_float(a, 64.0f)); */
int f(float a) {
  float t = a + 64.0f;
  return (int)t;
}
