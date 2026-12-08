#include <stdio.h>
int f(int x){
  int acc = 0;
  switch (x) {
  case 0: return 10;
  case 1: acc = 5;
  case 2: { int k = acc + 1; if (k > 3) return k * 100; acc = k; }
  default: for (;;) { if (++acc > 3) return acc; }
  }
}
int main(void){ printf("%d %d %d %d\n", f(0), f(1), f(2), f(7)); return 0; }
