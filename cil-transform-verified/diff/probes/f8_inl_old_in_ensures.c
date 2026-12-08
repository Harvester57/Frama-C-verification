#include <stdio.h>
int g;
/*@ ensures g == \old(g) + x; */
void add(int x){ g += x; x = 0; }
int main(void){
  int x = 5;
  add(x); add(x + 1);
  printf("%d %d\n", g, x);
  return 0;
}
