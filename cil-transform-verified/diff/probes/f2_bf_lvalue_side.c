#include <stdio.h>
struct S { int a : 5; unsigned b : 3; _Bool c : 1; } arr[3];
int cnt;
int f(void){ return cnt++ % 3; }
int main(void){
  arr[f()].a += 20;
  arr[f()].b -= 1;
  arr[f()].c += 3;
  arr[f()].a--;
  int r = arr[f()].b++;
  printf("%d %u %d | %d %u %d | %d %u %d | %d %d\n",
    arr[0].a, arr[0].b, arr[0].c, arr[1].a, arr[1].b, arr[1].c,
    arr[2].a, arr[2].b, arr[2].c, r, cnt);
  return 0;
}
