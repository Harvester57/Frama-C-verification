#include <stdio.h>
int cb(void);
int ca(void){ static int n = 0; return ++n; }
int main(void){ ca(); ca(); cb(); printf("%d %d\n", ca(), cb()); return 0; }
