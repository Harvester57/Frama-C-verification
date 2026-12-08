#include <stdio.h>
int main(void){
  /* C11 6.5.2.5 ex 8: goto loop reuses one object, re-initialised each evaluation */
  struct s { int i; } *p = 0, *q;
  int j = 0;
again:
  q = p, p = &((struct s){ j++ });
  if (j < 2) goto again;
  printf("%d %d\n", p == q && q->i == p->i, p->i);
  return 0;
}
