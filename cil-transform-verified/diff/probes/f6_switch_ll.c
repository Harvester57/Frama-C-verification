#include <stdio.h>
int main(void){
  long long v[] = {0x100000001LL, 1, -1, 0xFFFFFFFFLL, 0x7FFFFFFFFFFFFFFFLL};
  for (int i = 0; i < 5; i++) {
    switch (v[i]) {
    case 1: printf("one "); break;
    case 0x100000001LL: printf("big "); break;
    case -1: printf("neg "); break;
    case 0xFFFFFFFFLL: printf("u32max "); break;
    default: printf("def ");
    }
  }
  unsigned int ui = 0xFFFFFFFFu;
  switch (ui) { case -1: printf("uim1\n"); break; default: printf("uidef\n"); }
  return 0;
}
