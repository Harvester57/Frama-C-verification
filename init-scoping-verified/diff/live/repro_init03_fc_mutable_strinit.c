/* INIT-03 / GitHub issue #64 (Crash):
 * initialization.ml:301-305,371-374 (-lib-entry crashes with Self.fatal on fc_mutable StrInit).
 */
typedef char __attribute__((fc_mutable)) mchar;
const mchar s[4] = "abc";
int main(void) {
  return s[0];
}
