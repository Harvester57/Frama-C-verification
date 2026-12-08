#include <stdio.h>
int n;
int f(int v){ n++; return v; }
int main(void){
  int k = 0;
  while (f(k < 5) && (k++ || f(1))) {}
  do { k--; } while (f(k > 2) || (f(0) && f(1)));
  for (int i = 0; f(i < 3) && (i < 10 || f(0)); i++) k += i;
  printf("%d %d\n", k, n);
  return 0;
}
