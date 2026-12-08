#include <stdio.h>
int f();
int g(long);
int main(void){ printf("%d %d\n", f(3), g(1L<<40)); return 0; }
