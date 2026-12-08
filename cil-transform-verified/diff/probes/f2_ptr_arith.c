#include <stdio.h>
int main(void){
  int a[10]; for (int i=0;i<10;i++) a[i]=i*i;
  int *p = a; p += 3; int *q = p++; p -= 1; p += 2u;
  long n = -2; p += n;
  int *r = &a[9]; r -= (unsigned char)5;
  printf("%d %d %d %d\n", *p, *q, *r, (int)(r - p));
  char buf[8] = "abcdefg"; char *c = buf; c += sizeof(int); 
  printf("%c\n", *c);
  return 0;
}
