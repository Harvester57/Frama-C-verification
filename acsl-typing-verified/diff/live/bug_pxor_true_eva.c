/* Issue 237 (Eva): !(\true ^^ (x == x)) is true, but after the faulty
   simplification it becomes !\true, so Eva marks C invalid and treats the
   rest of the function as dead code. */
int r;
void f(int x)
{
  //@ assert C: !(\true ^^ (x == x));
  r = 1;
}
int main(void)
{
  f(0);
  return r;
}
