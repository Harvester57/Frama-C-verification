#include <stdio.h>
static int a = 5;
static int *pa = &a;
static const char msg[] = "ok";
static const char *pm = msg;
int main(void){ *pa += 1; printf("%d %s\n", a, pm); return 0; }
