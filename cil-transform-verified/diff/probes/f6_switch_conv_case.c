#include <stdio.h>
int main(void){
  unsigned char u = 1;
  switch (u) { case 257: printf("257 "); break; case 1: printf("1 "); break; }
  short s = -1;
  switch (s) { case 65535: printf("65535 "); break; case -1: printf("-1 "); break; }
  unsigned short us = 65535;
  switch (us) { case -1: printf("us-1 "); break; case 65535: printf("us65535 "); break; }
  int i = -1;
  switch (i) { case 0xFFFFFFFFu: printf("i0xF "); break; default: printf("idef "); }
  printf("\n");
  return 0;
}
