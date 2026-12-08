#include <stdio.h>
int cnt;
int f(int v){ cnt++; return v; }
int main(void){
  int r = 0;
  switch (f(2) + f(1)) { case 3: r = 1; case 4: r += 2; break; default: r = -1; }
  switch (cnt++) { case 2: r += 10; break; case 3: r += 20; }
  printf("%d %d\n", r, cnt);
  return 0;
}
