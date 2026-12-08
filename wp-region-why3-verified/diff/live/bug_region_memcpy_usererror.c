#ifndef __FRAMAC__
#include <stdio.h>
#endif
#include <string.h>
int x,y;
int main(void){int *a=&x,*b=&y; memcpy(&b,&a,sizeof b); x=1; *b=2;
  //@ assert A: x==1;
#ifndef __FRAMAC__
  printf("x=%d\n",x);
#endif
  return 0;}
