#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 5; i++) {
    int t = i;
    int u;
    if (i == 0) u = 100;
    t += 3;
    s = s * 3 + t;
    u = t;
    (void)u;
  }
  printf("%d\n", s);
  return 0;
}
