/* Adversarial Bridge-14: .light.c containing an unsupported string literal
   expression that parse_clight.ml must reject fail-closed (`parse_clight:`). */
int main(void);
int main(void)
{
  signed char *p;
  p = "hello";
  return 0;
}
