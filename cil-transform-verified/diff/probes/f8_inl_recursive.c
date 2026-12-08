#include <stdio.h>
int fact(int n){ if (n <= 1) return 1; return n * fact(n - 1); }
int main(void){
  int a = fact(5);
  int b = fact(1) + fact(3);
  printf("%d %d\n", a, b);
  return 0;
}
