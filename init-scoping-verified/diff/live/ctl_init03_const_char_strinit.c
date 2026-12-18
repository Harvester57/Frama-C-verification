/* Control for INIT-03 (#64): plain const char array StrInit succeeds under -lib-entry. */
const char s[4] = "abc";
int main(void) {
  return s[0];
}
