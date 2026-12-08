#include <stdio.h>
static int x = 1;
int getb(void);
int geta(void){ return x; }
int main(void){ x += 100; printf("%d %d\n", geta(), getb()); return 0; }
