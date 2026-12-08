/* Issue 238: the fold computes the remainder before testing the divisor
   for zero, so 1/0 escapes as an uncaught Division_by_zero exception. */
int main(void)
{
  int s = 0;
  //@ loop unroll 1/0;
  for (int i = 0; i < 10; i++) s++;
  return s;
}
