#include <stdio.h>
struct N { int v; struct N *next; };
int main(void){
  struct N c = {3, 0}, b = {2, &c}, a = {1, &b};
  struct N *p = &a; int s = 0;
  while (p && p->next && p->next->v > 0) { s += p->v; p = p->next; }
  int t = (p && p->v == 3) ? (p->next ? 99 : 77) : 55;
  printf("%d %d\n", s, t);
  return 0;
}
