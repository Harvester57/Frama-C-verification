#include <stdio.h>
int g;
int main(void){
  ({ g = 3; (void)0; });
  int v = ({ g++; g; }) + ({ int k = g; k * 2; });
  int w = ({ int x = 1; { int x = 2; g += x; } x; });
  printf("%d %d %d\n", g, v, w);
  return 0;
}
