/* GH #211 driver, C-expression path through constants that cabs2cil
   builds without a source text: the wide character constant L'\x100'
   (value 256, wchar_t is int here) and the multi-character constant
   '\1\0' (implementation-defined value; gcc and clang give 256).
   ISO C: each conversion to _Bool gives 1. */
#include <stdio.h>
#include <stddef.h>

enum { E_w = (_Bool)L'\x100' };
static _Bool s_w = L'\x100';
static char a_w[(_Bool)L'\x100' + 1];

int main(void) {
  wchar_t wc = L'\x100';
  int mc = '\1\0';
  _Bool l_w = L'\x100';
  _Bool l_cw = (_Bool)L'\x100';
  int i_cw = (_Bool)L'\x100' + 0;
  _Bool l_mc = '\1\0';
  int v_E_w = E_w;
  int v_s_w = s_w;
  int sz_w = (int)sizeof a_w;
  int taken = 0;
  if (l_cw) taken = 1;
  printf("wc=%d mc=%d l_w=%d l_cw=%d i_cw=%d l_mc=%d\n",
         (int)wc, mc, (int)l_w, (int)l_cw, i_cw, (int)l_mc);
  printf("E_w=%d s_w=%d sz_w=%d taken=%d\n", v_E_w, v_s_w, sz_w, taken);
  return 0;
}
