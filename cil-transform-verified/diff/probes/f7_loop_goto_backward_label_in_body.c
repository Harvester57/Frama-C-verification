#include <stdio.h>
int main(void){
  int s = 0, n = 0;
  for (int i = 0; i < 3; i++) {
  L: s++;
    if (n++ < 5 && i == 1) goto L;
  }
  printf("%d %d\n", s, n);
  return 0;
}
