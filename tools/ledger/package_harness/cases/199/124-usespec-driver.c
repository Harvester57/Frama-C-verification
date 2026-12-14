/* GH #124 (package 199, case usespec): under -eva-use-spec f, Eva builds the
   state after the call from the assigns clause of f, without analysing its
   body, and emits the status of ensures g == \old(g) with no hypothesis:
   -report lists it Valid, among the completely validated properties. The
   body increments g, so the run gives g == \old(g) + 1. Without
   -eva-use-spec, Eva analyses the body and reports the postcondition
   invalid. g and f are the package case verbatim; main keeps the old value
   of g and prints both after the call. */
#include <stdio.h>

int g;

/*@ assigns \nothing;
    ensures g == \old(g); */
void f(void) {
  g++;
}

int main(void) {
  g = 0;
  int old_g = g;
  f();
  printf("after call f: old_g=%d g=%d (g == old_g)=%d\n", old_g, g, g == old_g);
  return 0;
}
