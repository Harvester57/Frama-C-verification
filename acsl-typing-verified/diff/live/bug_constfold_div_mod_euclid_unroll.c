/* Issue 238: Logic_utils.constFoldBinOpToInt folds ACSL -7/2 with
   Euclidean division (-4) instead of truncation (-3); the unroll level
   becomes 9 instead of 10 and the 10-iteration loop is not fully unrolled. */
int main(void)
{
  int s = 0;
  //@ loop unroll (-7/2 + 13);
  for (int i = 0; i < 10; i++) s++;
  //@ check S: s == 10;
  return s;
}
