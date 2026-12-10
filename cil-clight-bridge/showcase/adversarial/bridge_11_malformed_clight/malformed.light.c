/* Adversarial Bridge-11: Malformed CompCert -dclight input containing an
   unsupported volatile builtin and standalone dropped expression statement
   that a permissive parser would silently turn into SSkip. */
int main(void);
int main(void)
{
  int x;
  x = 0;
  builtin volatile unknown_op(x);
  x + 1;
  return x;
}
