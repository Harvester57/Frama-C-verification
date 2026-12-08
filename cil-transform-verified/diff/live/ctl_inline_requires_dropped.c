/* ctl_inline_requires_dropped (#253 control): the same source without
   -inline-calls; Eva and WP report the violated precondition. */
/*@ requires d != 0;
    ensures \result == n / d; */
int dv(int n, int d){ return d ? n / d : 0; }
int main(void){
  int r = dv(7, 0);
  //@ assert r == 0;
  return r;
}
