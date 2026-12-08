#include <stdio.h>
int main(void){
  int n = 3;
  typedef int T[n];
  n += 5;
  T x;
  int y[n];
  printf("%d %d\n", (int)sizeof(T), (int)sizeof(x));
  printf("%d\n", (int)sizeof(y));
  return 0;
}
