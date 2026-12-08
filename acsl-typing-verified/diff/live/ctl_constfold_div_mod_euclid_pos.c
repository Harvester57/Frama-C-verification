/* Control for issue 238: with nonnegative operands Euclidean and truncated
   division agree, 7/2 + 7 folds to 10 and the loop is fully unrolled. */
int main(void)
{
  int s = 0;
  //@ loop unroll (7/2 + 7);
  for (int i = 0; i < 10; i++) s++;
  //@ check S: s == 10;
  return s;
}
