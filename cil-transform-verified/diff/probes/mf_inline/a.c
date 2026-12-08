#include <stdio.h>
static inline int sq(int v){ return v * v; }
int gb(int);
int main(void){ printf("%d %d\n", sq(3), gb(3)); return 0; }
