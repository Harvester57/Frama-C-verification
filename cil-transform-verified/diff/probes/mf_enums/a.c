#include <stdio.h>
enum E { A, B, C };
int fb(void);
int main(void){ enum E e = C; printf("%d %d\n", (int)e, fb()); return 0; }
