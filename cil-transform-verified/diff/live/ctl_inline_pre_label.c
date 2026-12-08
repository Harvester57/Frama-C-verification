/* ctl_inline_pre_label (#247 control): the same source without
   -inline-calls; Eva reports the assertion invalid. */
int g = 0;
void f(void) {
  /*@ assert pre: \at(g, Pre) == 0; */
  g++;
}
int main(void) {
  g = 5;
  f();
  return g;
}
