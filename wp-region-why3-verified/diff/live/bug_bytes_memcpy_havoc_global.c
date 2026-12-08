#ifndef __FRAMAC__
#include <stdio.h>
#endif
char t[4];
/*@ assigns t[2..3]; */ void g(void){ t[2]=7; }
void f(void){ t[2]=5; g();
  //@ assert A: t[2]==5;
#ifndef __FRAMAC__
  printf("t[2]=%d\n",t[2]);
#endif
}
int main(void){ f(); return 0; }
