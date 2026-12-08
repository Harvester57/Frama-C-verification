#include <stdio.h>
struct P { int x, y; };
int main(void){
  struct P *q = 0; int i = 0, s = 0;
again:
  q = &(struct P){ .x = i, .y = 5 };
  s += q->y; q->y = 100;
  if (++i < 4) goto again;
  printf("%d %d %d\n", s, q->x, q->y);
  return 0;
}
