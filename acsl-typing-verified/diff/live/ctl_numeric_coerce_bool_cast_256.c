/* Control for issue 240: 256 does not fit in 8 bits, the cast is kept. */
void g(void)
{
  /*@ assert C: (_Bool)256 == 1; */
}
