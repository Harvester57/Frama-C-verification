#include <stdio.h>
int main(void){
  int i = 0, s = 0;
  while (({ i++; i < 5; })) s += ({ int q = i * i; q; });
  int t = ({ int a = 3; a; }) ? ({ s++; s; }) : ({ s--; s; });
  printf("%d %d %d\n", i, s, t);
  return 0;
}
