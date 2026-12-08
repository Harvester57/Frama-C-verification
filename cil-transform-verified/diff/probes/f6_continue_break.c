#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 8; i++) {
    switch (i % 4) {
    case 0: continue;
    case 1: for (int j = 0; j < 10; j++) { if (j == 3) break; s += j; } break;
    case 2: { int k = 0; while (1) { if (++k > 4) break; } s += k * 100; }
    default: s += 1000;
    }
    s += 10000;
  }
  printf("%d\n", s);
  return 0;
}
