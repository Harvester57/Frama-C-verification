#include <stdio.h>
int main(void){
  int i = 100, s = 0;
  for (int i = 0; i < 3; i++) { int i2 = i; { int i = i2 * 10; s += i; } }
  printf("%d %d\n", i, s);
  return 0;
}
