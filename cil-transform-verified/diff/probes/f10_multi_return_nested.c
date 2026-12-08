#include <stdio.h>
int f(int x){
  int r = 1;
  if (x > 0) {
    int t = x * 2;
    if (t > 10) { int u = t + 1; return u; }
    for (int i = 0; i < x; i++) { int w = i * t; if (w > 6) return w + r; r += w; }
    return -r;
  } else {
    { int z = -x; if (z == 3) return 33; }
  }
  return r;
}
int main(void){
  int s = 0;
  for (int i = -4; i < 8; i++) s = s * 3 + f(i);
  printf("%d\n", s);
  return 0;
}
