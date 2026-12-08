/* Issue 242: subtraction of pointers to incompatible types (int * and
   char *) is accepted in ACSL by inserting a cast. */
void f(int *p, char *q)
{
  /*@ assert p - q == 1; */
}
