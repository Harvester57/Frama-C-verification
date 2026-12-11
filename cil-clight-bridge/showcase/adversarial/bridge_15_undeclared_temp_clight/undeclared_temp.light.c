/* Adversarial Bridge-15: .light.c referencing undeclared temporary $99,
   which parse_clight.ml must reject fail-closed (`parse_clight:`). */
int main(void);
int main(void)
{
  int x;
  x = $99;
  return x;
}
