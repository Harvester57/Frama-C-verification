#include <stdio.h>
int main(void){
  signed char c = (signed char)255;
  switch (c) { case -1: printf("m1\n"); break; case 255: printf("255\n"); break; default: printf("def\n"); }
  unsigned char u = 255;
  switch (u) { case -1: printf("um1\n"); break; case 255: printf("u255\n"); break; default: printf("udef\n"); }
  return 0;
}
