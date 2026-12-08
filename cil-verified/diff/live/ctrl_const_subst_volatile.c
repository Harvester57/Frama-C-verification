/* Control of bug_const_subst_volatile: a const (non-volatile) global may be
   substituted: the value is 5 with and without -constfold. */
#include "show.h"
const int sw = 5;
int read_sw(void) { return sw; }
int main(void)
{
  SHOW(h, read_sw());
  return 0;
}
