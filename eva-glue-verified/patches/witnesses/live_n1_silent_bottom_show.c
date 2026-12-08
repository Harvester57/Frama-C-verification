/* Live candidate N1, variant with a Frama_C_show_each after the read, to
   tell whether the analysis continues past the read (dead read with no
   alarm) or stops there with an alarm. */
volatile int nd;
int *p, *q, r;
void Frama_C_show_each_after_read(int);
int main(void) {
  {
    int y = 1, z = 2;
    p = nd ? &y : &z;
    q = p;
  }
  r = *q; /* READ */
  Frama_C_show_each_after_read(r);
  return r;
}
