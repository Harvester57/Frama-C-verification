#include <stdio.h>
struct S { int v[3]; } arr[3];
int cnt;
struct S *pick(void){ cnt++; return &arr[cnt % 3]; }
int main(void){
  pick()->v[1] += 5;
  pick()->v[2] -= 1;
  (*pick()).v[0]++;
  printf("%d %d %d | %d %d %d | %d %d %d | %d\n",
    arr[0].v[0],arr[0].v[1],arr[0].v[2],arr[1].v[0],arr[1].v[1],arr[1].v[2],
    arr[2].v[0],arr[2].v[1],arr[2].v[2],cnt);
  return 0;
}
