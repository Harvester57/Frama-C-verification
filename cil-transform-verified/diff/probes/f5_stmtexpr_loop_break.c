#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 10; i++) {
    s += ({ int r; if (i == 5) break; r = i; r; });
  }
  int t = 0;
  for (int i = 0; i < 6; i++) {
    t += ({ if (i & 1) continue; i * 10; });
  }
  printf("%d %d\n", s, t);
  return 0;
}
