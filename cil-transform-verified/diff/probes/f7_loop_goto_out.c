#include <stdio.h>
int main(void){
  int s = 0, i;
  for (i = 0; i < 10; i++) {
    s += i;
    if (s > 12) goto done;
  }
  s = -1;
done:
  printf("%d %d\n", s, i);
  return 0;
}
