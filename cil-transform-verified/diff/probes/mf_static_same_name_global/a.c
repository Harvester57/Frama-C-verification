#include <stdio.h>
int shared = 7;
int fb(void);
static int shared_s = 1;
int main(void){ printf("%d %d %d\n", shared, shared_s, fb()); return 0; }
