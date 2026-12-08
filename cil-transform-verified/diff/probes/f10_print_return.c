#include <stdio.h>
int f(int x){
  int r;
  if (x < 0) { r = -1; goto out; }
  for (int i = 0; i < x; i++) if (i * i > x) return i;
  r = x;
out:
  return r * 2;
}
int main(void){ printf("%d %d %d\n", f(-5), f(20), f(0)); return 0; }
