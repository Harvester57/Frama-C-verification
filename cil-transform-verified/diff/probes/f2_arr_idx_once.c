#include <stdio.h>
int n, a[5];
int f(void){ n = n*10 + 1; return n % 5; }
int g(void){ n = n*10 + 2; return 7; }
int main(void){
  a[f()] += 3;
  a[f()] *= 2;
  a[f()]++;
  ++a[f()];
  a[f()] <<= 1;
  printf("%d %d %d %d %d %d\n", a[0], a[1], a[2], a[3], a[4], n);
  return 0;
}
