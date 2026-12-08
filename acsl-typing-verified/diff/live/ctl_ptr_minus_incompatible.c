/* Control for issue 242: comparing the same incompatible pointers is
   rejected by the typer. */
void g(int *p, char *q)
{
  /*@ assert p == q; */
}
