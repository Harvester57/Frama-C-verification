/* bug_inline_pre_label (#247): -inline-calls f keeps \at(e, Pre) of the
   callee, which then denotes the pre-state of the caller main (g == 0)
   instead of the pre-state of f (g == 5). */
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
