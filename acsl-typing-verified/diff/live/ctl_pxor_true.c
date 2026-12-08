/* Control for issue 237: no \true operand, the ^^ is kept and the false
   assertion is not proved. */
void g(int x)
{
  //@ assert D: (x == x) ^^ (x == x);
}
