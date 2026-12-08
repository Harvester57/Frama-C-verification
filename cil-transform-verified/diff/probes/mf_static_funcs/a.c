#include <stdio.h>
static int h(int v){ return v + 1; }
int gb(int);
int (*pa)(int) = h;
int main(void){ printf("%d %d %d\n", h(1), gb(1), pa(10)); return 0; }
