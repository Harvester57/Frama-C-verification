#include <stdio.h>
int main(void){
  unsigned char u = 255; int r = u++; printf("%d %d ", r, u);
  signed char s = -128; r = s--; printf("%d %d ", r, s);
  unsigned short us = 0; r = --us; printf("%d %d ", r, us);
  float f = 0.5f; double d = f++; printf("%g %g ", d, f);
  int *p = 0; int a[2]; p = a; int *o = p++; printf("%d\n", (int)(p - o));
  return 0;
}
