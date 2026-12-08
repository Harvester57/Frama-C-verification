#include <stdio.h>
struct P { int x; int y; };
int main(void){
  struct P p = ({ struct P q = {1, 2}; q.x += 10; q; });
  int y = ({ struct P q = {3, 4}; q; }).y;
  printf("%d %d %d\n", p.x, p.y, y);
  return 0;
}
