/* Adversarial Bridge-21: Non-extern zero-length/incomplete array definition
   `int bad_arr[0];` must be rejected fail-closed with GlobalInitMismatch. */
int main(void);
int bad_arr[0];
int main(void)
{
  return *(bad_arr + 0) - *(bad_arr + 0);
}
