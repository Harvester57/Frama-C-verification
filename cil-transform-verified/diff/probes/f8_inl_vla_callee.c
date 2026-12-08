#include <stdio.h>
int f(int n){ int v[n]; for (int i = 0; i < n; i++) v[i] = i * i; return v[n - 1] + (int)sizeof v; }
int main(void){
  int s = 0;
  for (int k = 1; k < 4; k++) s += f(k);
  printf("%d\n", s);
  return 0;
}
