/* Live candidate R4/N2 (symbolic locations): the key t[i] (non-constant i)
   is written with &l or &g, then l dies at the end of the block. Reading
   t[i] afterwards copies an indeterminate pointer when nd != 0 (UB). */
volatile int nd;
int g;
int *t[2];
int i;
int main(void) {
  i = nd ? 0 : 1;
  t[0] = 0;
  t[1] = 0;
  {
    int l = 1;
    t[i] = nd ? &l : &g;
  }
  int *r = t[i]; /* READ */
  return r == &g;
}
