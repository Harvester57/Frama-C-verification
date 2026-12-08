#include <stdio.h>
int *gp = (int[]){1, 2, 3};
struct S { int *p; } gs = { (int[]){7, 8} };
int main(void){
  gp[1] += 40; gs.p[0]++;
  printf("%d %d %d %d\n", gp[0], gp[1], gp[2], gs.p[0] + gs.p[1]);
  return 0;
}
