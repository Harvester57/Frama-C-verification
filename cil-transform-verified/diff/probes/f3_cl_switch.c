#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 4; i++) {
    switch (i) {
    case 0: case 2: { int *p = (int[]){i, 1}; s += p[1]; p[1] = 9; break; }
    default: s += ((int[]){4,5})[i % 2];
    }
  }
  printf("%d\n", s);
  return 0;
}
