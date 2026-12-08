/* Live candidate R4/N2 (symbolic locations): the key *u is written, then
   the pointed local l dies. Reading *u afterwards is UB when nd != 0. */
volatile int nd;
int g;
int main(void) {
  int *u;
  {
    int l;
    u = nd ? &l : &g;
    *u = 5;
  }
  int v = *u; /* READ */
  return v;
}
