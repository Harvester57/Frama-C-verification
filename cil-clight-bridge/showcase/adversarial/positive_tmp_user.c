/* Positive glue regression check: user-declared local variables named
   `tmp_user` and `tmp` must NOT be misclassified as CIL temporaries by
   export_cil_sexp.ml (`is_cil_temp`), must serialize with `temp: false`
   and `kind: "var"`, and must certify end-to-end through fc-certc. */
#include <stdint.h>

static uint32_t compute_with_tmp_user(uint32_t a, uint32_t b) {
  uint32_t tmp_user = a + b;
  uint32_t tmp = tmp_user ^ 0x5a5a5a5au;
  return tmp + tmp_user;
}

int main(void) {
  uint32_t r = compute_with_tmp_user(100u, 23u);
  if (r != 0x5a5a5a9cu) {
    return 1;
  }
  return 0;
}
