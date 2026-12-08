#include <stdio.h>
int main(void){
  int *p = &(int){5};
  *p += 1;
  int v = (int){*p} * 2;
  const char *s = (const char[]){"hi"};
  double *d = (double[]){[2] = 3.5, [0] = 1.25};
  printf("%d %d %s %g %g %g\n", *p, v, s, d[0], d[1], d[2]);
  return 0;
}
