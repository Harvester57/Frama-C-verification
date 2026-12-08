#include <stdio.h>
int main(void){
  int tot = 0;
  for (int i = 1; i <= 4; i++) {
    int v[i];
    for (int j = 0; j < i; j++) v[j] = j + i;
    tot += (int)sizeof v + v[i - 1];
  }
  printf("%d\n", tot);
  return 0;
}
