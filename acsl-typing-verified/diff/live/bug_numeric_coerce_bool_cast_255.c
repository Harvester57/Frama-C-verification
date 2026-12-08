/* Issue 240: same defect at the 8-bit boundary, (_Bool)255 is 1. */
void f(void)
{
  /*@ assert A: (_Bool)255 == 255; */
}
