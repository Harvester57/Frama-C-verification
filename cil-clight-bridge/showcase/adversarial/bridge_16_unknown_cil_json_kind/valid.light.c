/* Adversarial Bridge-16: Valid .light.c paired with malformed_cil.json
   containing an unknown CIL statement kind, which cil_clight_validator.ml
   must reject fail-closed with ValidateGlueError (`validate_glue:`). */
int main(void);
int main(void)
{
  int x;
  x = 0;
  return x;
}
