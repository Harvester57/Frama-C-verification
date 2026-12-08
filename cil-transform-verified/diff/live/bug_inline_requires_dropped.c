/* bug_inline_requires_dropped (#253): -inline-calls dv drops the requires
   of the inlined callee, so the call dv(7, 0), which violates d != 0, gets
   no precondition check (Eva and WP). */
/*@ requires d != 0;
    ensures \result == n / d; */
int dv(int n, int d){ return d ? n / d : 0; }
int main(void){
  int r = dv(7, 0);
  //@ assert r == 0;
  return r;
}
