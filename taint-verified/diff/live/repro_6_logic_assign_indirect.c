volatile int v;
int secret, mid, out;

/*@ assigns out \from mid; */
void spec_copy(void);

int main(void) {
  secret = v;
  /*@ taint secret; */
  mid = 0;
  if (secret) mid = 1;
  spec_copy();
  /*@ check repro_target: !\tainted_indirectly(out); */
  return out;
}
