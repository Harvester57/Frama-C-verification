#include <stdio.h>
int main(void){
  int src[13], dst[13] = {0};
  for (int i = 0; i < 13; i++) src[i] = i + 1;
  int count = 13; int *to = dst, *from = src;
  int n = (count + 7) / 8;
  switch (count % 8) {
  case 0: do { *to++ = *from++;
  case 7:      *to++ = *from++;
  case 6:      *to++ = *from++;
  case 5:      *to++ = *from++;
  case 4:      *to++ = *from++;
  case 3:      *to++ = *from++;
  case 2:      *to++ = *from++;
  case 1:      *to++ = *from++;
          } while (--n > 0);
  }
  int s = 0; for (int i = 0; i < 13; i++) s = s * 3 + dst[i];
  printf("%d\n", s);
  return 0;
}
