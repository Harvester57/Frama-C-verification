#include <stdio.h>
int main(void){
  int n = 0;
  int v = ({ int t = 0; loop: t += 2; if (t < 7) goto loop; t; });
  int w = ({ int u = 3; if (u > 2) goto out; u = 100; out: u + n; });
  printf("%d %d\n", v, w);
  return 0;
}
