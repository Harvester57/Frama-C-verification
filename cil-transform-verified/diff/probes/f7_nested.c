#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      if (j > i) break;
      if ((i + j) % 2) continue;
      s = s * 2 + i + j;
    }
    if (s > 1000) break;
  }
  printf("%d\n", s);
  return 0;
}
