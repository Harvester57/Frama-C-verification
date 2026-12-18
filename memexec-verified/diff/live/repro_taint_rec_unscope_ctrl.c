/* Control for live_taint_rec_unscope: non-recursive helper call preserves caller local taint */
volatile int v;
int secret;
int out;

void helper(int n) {
  int loc = 0;
  if (n > 0) {
    out = loc;
  }
}

void caller(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    helper(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = v;
  /*@ taint secret; */
  caller(1);
  Frama_C_domain_show_each_out(out);
  return 0;
}
