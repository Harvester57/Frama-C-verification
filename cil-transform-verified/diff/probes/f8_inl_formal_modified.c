#include <stdio.h>
void f(int a, int *p){ a = a * 3; *p += a; a = 0; }
int main(void){
  int a = 2, b = 10;
  f(a, &b);
  f(a, &a);
  printf("%d %d\n", a, b);
  return 0;
}
