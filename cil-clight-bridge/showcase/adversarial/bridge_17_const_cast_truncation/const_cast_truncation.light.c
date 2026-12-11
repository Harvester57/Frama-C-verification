/* Adversarial Bridge-17: Out-of-range constant cast `(unsigned char) 300`
   must NOT be silently retagged to EConstInt(300, u8); preserving ECast
   ensures Rocq rejects the mismatch against CIL `x = 44` with
   ImplicitCastMismatch. */
int main(void);
int main(void)
{
  unsigned char x;
  x = (unsigned char) 300;
  return (int) x;
}
