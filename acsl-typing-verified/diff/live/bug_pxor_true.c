/* Issue 237: Logic_const.pxor simplifies \true ^^ q to \true instead of
   !q. Both assertions are false (q is x == x, i.e. true) but are printed
   as \true and proved by WP. */
void f(int x)
{
  //@ assert A: \true ^^ (x == x);
  //@ assert B: (x == x) ^^ \true;
}
