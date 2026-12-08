/* Issue 238: the fold uses Euclidean remainder for ACSL %: -7%2 folds to 1
   instead of -1, the unroll level becomes 8 instead of 10 and the
   10-iteration loop is not fully unrolled. */
int main(void)
{
  int s = 0;
  //@ loop unroll (9 - -7%2);
  for (int i = 0; i < 10; i++) s++;
  //@ check S: s == 10;
  return s;
}
