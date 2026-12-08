#include <stdio.h>
struct In { int a[2]; };
struct Out { struct In in; int b; };
int main(void){
  int t = 0;
  for (int i = 0; i < 3; i++) {
    struct Out *o = &(struct Out){ .in = { .a = { i } }, .b = i * 3 };
    t += o->in.a[0] + o->in.a[1] + o->b;
    o->in.a[1] = 1000;
  }
  printf("%d\n", t);
  return 0;
}
