/* Adversarial Bridge-19: Tampered global pointer-offset initializer
   (offset 4 instead of offset 8). Rocq must reject with GlobalInitMismatch. */
int main(void);
int arr[4] = { 10, 20, 30, 40, };
int *ptr = (void *)((char *)&arr + 4);
int main(void)
{
  return *ptr - *ptr;
}
