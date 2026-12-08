#ifndef __FRAMAC__
#include <stdio.h>
#endif
/*@ assigns t[2..3]; */ void g(char *t){ t[2]=7; }
void f(char *t){ t[2]=5; g(t);
  //@ assert A: t[2]==5;
#ifndef __FRAMAC__
  printf("t[2]=%d\n",t[2]);
#endif
}
char buf[4];
int main(void){ f(buf); return 0; }
