/* bug_watch_outside_fatal (#110): a non-constant watchpoint size is reported
   as an internal fatal error. */
#include "__fc_builtin.h"
int main(void)
{
  int x = 3;
  Frama_C_watch_value(&x, Frama_C_size_t_interval(1, 4), 3, 2);
  x = 4;
  return x;
}
