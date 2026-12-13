/* #240 / package 57: C value of the logic terms; C11 6.3.1.2: conversion to
   _Bool gives 0 if the value compares equal to 0, else 1. The main body of the
   package file (int x = 2) is reproduced and the check expressions printed. */
#include <stdio.h>

enum { TWO = 2 };

int main(void) {
  int x = 2;
  printf("bool_two_bad (_Bool)2 == 2: %d\n", (_Bool)2 == 2);
  printf("bool_two     (_Bool)2 == 1: %d\n", (_Bool)2 == 1);
  printf("c2 (_Bool)2 == 2: %d\n", (_Bool)2 == 2);
  printf("c6 (_Bool)TWO == 2: %d\n", (_Bool)TWO == 2);
  printf("c3 (_Bool)x == 1: %d\n", (_Bool)x == 1);
  printf("(_Bool)255 == 255: %d\n", (_Bool)255 == 255);
  return 0;
}
