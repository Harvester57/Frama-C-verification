#include <stddef.h>
#include <stdio.h>
int main(void) {
  const wchar_t *ws = L"é";
  int len = (int)(sizeof(L"é") / sizeof(wchar_t));
  int c0 = (int)ws[0];
  int wc = (int)L'é';
  printf("len=%d c0=%d wc=%d\n", len, c0, wc);
  return (len == 2 && c0 == 0xe9 && wc == 0xe9) ? 1 : 0;
}
