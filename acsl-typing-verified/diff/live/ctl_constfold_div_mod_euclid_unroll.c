/* Control for issue 238: literal unroll level 10 fully unrolls the loop. */
int main(void)
{
  int s = 0;
  //@ loop unroll 10;
  for (int i = 0; i < 10; i++) s++;
  //@ check S: s == 10;
  return s;
}
