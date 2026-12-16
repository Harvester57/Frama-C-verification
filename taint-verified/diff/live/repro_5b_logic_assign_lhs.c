volatile int v;
int secret, idx, a[4];

/*@ assigns a[k] \from \nothing; */
void spec_arr(int k);

int main(void) {
  secret = v;
  /*@ taint secret; */
  idx = secret ? 1 : 2;
  spec_arr(idx);
  /*@ check repro_target: !\tainted(a[1]); */
  return a[1];
}
