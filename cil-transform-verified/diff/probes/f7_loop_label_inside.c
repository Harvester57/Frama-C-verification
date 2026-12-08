#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 4; i++) {
    int k = 0;
  retry:
    k++;
    if (k < i) goto retry;
    s = s * 10 + k;
  }
  printf("%d\n", s);
  return 0;
}
