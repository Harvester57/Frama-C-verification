/* Control for issue 237 (Eva): without a \true operand the negated xor is
   not simplified; the assertion is not invalid and the code after it stays
   reachable. */
int r;
void f(int x)
{
  //@ assert E: !((x == x) ^^ (x == x));
  r = 1;
}
int main(void)
{
  f(0);
  return r;
}
