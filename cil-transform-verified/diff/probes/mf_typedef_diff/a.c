#include <stdio.h>
typedef int T;
T va = 3;
int fb(void);
int main(void){ T t = -1; printf("%d %d %d\n", (int)sizeof(T), t < 0, fb()); return 0; }
