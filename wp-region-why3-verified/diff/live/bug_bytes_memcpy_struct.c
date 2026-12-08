#ifndef __FRAMAC__
#include <stdio.h>
#endif
struct S{char a; char b;} arr[2];
int main(void){ arr[0].a=1; arr[1].a=2; arr[0]=arr[1];
  //@ assert A: arr[0].a==1;
#ifndef __FRAMAC__
  printf("arr[0].a=%d\n",arr[0].a);
#endif
  return 0;}
