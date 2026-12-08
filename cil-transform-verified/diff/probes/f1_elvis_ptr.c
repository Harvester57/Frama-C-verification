#include <stdio.h>
int cnt; int arr[3] = {10,20,30};
int *g(int i){ cnt++; return i ? &arr[i] : 0; }
int main(void){
  int *p = g(2) ?: g(1);
  int *q = g(0) ?: g(1);
  printf("%d %d %d\n", *p, *q, cnt);
  return 0;
}
