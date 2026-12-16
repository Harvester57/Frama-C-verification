/* Adversarial Bridge-14: .light.c containing an unsupported wide string literal
   L"hello" that parse_clight.ml must reject fail-closed (`parse_clight: unsupported string literal`). */
int main(void);
int const __stringlit_1[6] = L"hello";
int main(void)
{
  return 0;
}
