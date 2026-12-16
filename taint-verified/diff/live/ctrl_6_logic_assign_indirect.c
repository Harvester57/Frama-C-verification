volatile int v;
int secret, mid, out;

void body_copy(void) {
  out = mid;
}

int main(void) {
  secret = v;
  /*@ taint secret; */
  mid = 0;
  if (secret) mid = 1;
  body_copy();
  /*@ check ctrl_target: !\tainted_indirectly(out); */
  return out;
}
