#include <stdio.h>
extern int arr[];
int total(void);
int main(void){ arr[2] = 9; printf("%d %d\n", arr[0] + arr[2], total()); return 0; }
