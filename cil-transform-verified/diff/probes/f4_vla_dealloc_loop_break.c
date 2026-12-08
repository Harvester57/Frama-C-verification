#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 1; i < 100; i++) {
    int v[i];
    v[0] = i;
    if (i == 5) break;
    if (i & 1) continue;
    s += v[0] + (int)sizeof v;
  }
  printf("%d\n", s);
  return 0;
}
