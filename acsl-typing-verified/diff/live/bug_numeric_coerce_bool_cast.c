/* Issue 240: Logic_utils.numeric_coerce erases the logic cast (_Bool)2
   (Cil.fitsInInt IBool treats _Bool as an 8-bit type), so the false
   assertion is printed as 2 == 2 and proved. */
void f(void)
{
  /*@ assert A: (_Bool)2 == 2; */
}
