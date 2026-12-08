/* Live candidate N3 (precision, kernel patch backward_mult_int_left):
   values of x reaching the call under the native and the patched kernel. */
volatile int nd;
void Frama_C_show_each(int);
int main(void) {
  int x = nd;
  int y = nd ? 0 : 2;
  int z = nd ? -6 : 6;
  if (x * y == z) Frama_C_show_each(x);
  return 0;
}
