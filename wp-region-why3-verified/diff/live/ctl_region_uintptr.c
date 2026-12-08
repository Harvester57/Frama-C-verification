#include <stdint.h>
int x;
int main(void){ int *q=(int*)(uintptr_t)&x; x=1; *q=2;
  //@ assert A: x==1;
  return 0;}
