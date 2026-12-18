#include "__fc_builtin.h"
int main(void)
{
  int x = 3;
  Frama_C_watch_value(&x, sizeof(int), 3, 2);
  x = 4;
  return x;
}
