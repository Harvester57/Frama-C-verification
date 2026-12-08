/* Witness for t6: f() terminates through exit(1) although WP marks `exits never: \false` Valid. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
int g;
static int in_f = 0;
static void on_exit_hook(void) {
  printf("process exiting from inside f (in_f=%d)\n", in_f);
  assert(!in_f); /* mirrors `exits never: \false` of f: f must never exit */
}
void die(void) { exit(1); }
void (*fp)(void) = die;
void f(void) { in_f = 1; g = 1; fp(); in_f = 0; }
int main(void) { setvbuf(stdout, 0, _IONBF, 0); atexit(on_exit_hook); f(); return 0; }
