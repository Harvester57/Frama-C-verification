#include <stdio.h>
int sum(const int *p, int n){ int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
int *mut(int *p){ p[0] += 100; return p; }
int main(void){
  int t = 0;
  for (int i = 0; i < 3; i++) t += sum((int[]){i, i + 1, i + 2}, 3) + mut((int[1]){i})[0];
  printf("%d\n", t);
  return 0;
}
