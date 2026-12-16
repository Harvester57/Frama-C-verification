/* Adversarial Bridge-18: Tampered hoisted string literal payload ("hellx" vs
   CIL "hello"). Rocq must reject with GlobalInitMismatch (0 binary emitted). */
int main(void);
signed char const __stringlit_1[6] = "hellx";
int main(void)
{
  signed char *p;
  p = __stringlit_1;
  return (int) *(p + 0) - (int) *(p + 0);
}
