#ifndef __FRAMAC__
#include <stdio.h>
#endif
int main(void){ const char *s="\xff"; char c=s[0];
  //@ assert A: c==255;
#ifndef __FRAMAC__
  printf("c=%d\n",c);
#endif
  return 0;}
