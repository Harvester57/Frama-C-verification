#include <stdio.h>
int f(int n){ int s = 0; L: s += n; if (--n > 0) goto L; return s; }
int main(void){
  int a = f(3);
  int b = f(4);
  printf("%d %d\n", a, b);
  return 0;
}
