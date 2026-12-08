#include <stdio.h>
int find(const int *a, int n, int v){
  for (int i = 0; i < n; i++) { if (a[i] == v) return i; if (a[i] < 0) break; }
  return -1;
}
int main(void){
  int a[] = {5, 7, 9, -1, 4};
  int r = 0;
  for (int k = 0; k < 3; k++) r = r * 10 + find(a, 5, a[k]);
  r = r * 10 + find(a, 5, 4);
  printf("%d\n", r);
  return 0;
}
