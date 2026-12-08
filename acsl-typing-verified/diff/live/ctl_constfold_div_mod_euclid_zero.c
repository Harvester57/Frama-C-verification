/* Control for issue 238: a nonzero divisor folds without crashing. */
int main(void)
{
  int s = 0;
  //@ loop unroll 2/1;
  for (int i = 0; i < 10; i++) s++;
  return s;
}
