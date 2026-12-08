#include <stdio.h>
struct S { int a; int b; };
int fb(void);
int fa(void){ struct S s = {1, 2}; return s.a * 10 + s.b + (int)sizeof(struct S); }
int main(void){ printf("%d %d\n", fa(), fb()); return 0; }
