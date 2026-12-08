#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 6; i++) {
    switch (i % 3) {
    case 0: s += 1; break;
    case 1: s += 10; continue;
    default: s += 100;
    }
    s *= 2;
  }
  printf("%d\n", s);
  return 0;
}
