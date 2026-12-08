/* Control for issue 240: the cast is applied to a variable, so it is not
   erased and the false property stays unproved. */
void g(void)
{
  /*@ assert B: \forall integer n; n == 2 ==> (_Bool)n == 2; */
}
