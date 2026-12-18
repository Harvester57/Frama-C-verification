/* Adversarial Bridge-39: Tampered Clight dropping the trailing statement
   `g_after = acc;` after a `while (1)` loop that DOES contain a `break;`.
   Tier C dead-after-infinite-loop elimination must only drop trailing code
   after break-free infinite loops; Rocq must reject with ControlFlowMismatch. */
void run_loop_with_break(int);
int main(void);
int g_after = 0;

void run_loop_with_break(int n)
{
  int acc;
  acc = 0;
  while (1) {
    /*skip*/;
    acc = acc + 1;
    if (acc >= n) {
      break;
    }
  }
}

int main(void)
{
  run_loop_with_break(3);
  if (g_after == 3) {
    return 0;
  }
  return 1;
  return 0;
}
