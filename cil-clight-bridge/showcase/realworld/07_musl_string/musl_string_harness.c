/* Real-World Module 07: musl 1.2.5 string primitives (verbatim upstream sources).
   Includes unmodified musl memcmp.c, strcmp.c, strncmp.c, and strcpy.c under
   prefixed symbol names to avoid libc collisions during native linking. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/*@ assigns \nothing; */
extern int putchar(int c);

#define memcmp musl_memcmp
#include "memcmp.c"
#undef memcmp

#define strcmp musl_strcmp
#include "strcmp.c"
#undef strcmp

#define strncmp musl_strncmp
#include "strncmp.c"
#undef strncmp

static void emit_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

static const char s_alpha[16] = "frama-c-certc";
static const char s_beta[16] = "frama-c-compc";

int main(void) {
  char buf1[16];
  char buf2[16];
  uint32_t digest = 0U;
  int32_t i;
  int32_t iter;
  int32_t status = 0;

  for (i = 0; i < 16; i = i + 1) {
    buf1[i] = s_alpha[i];
    buf2[i] = s_beta[i];
  }

  if (musl_strcmp(buf1, s_alpha) != 0) {
    status = 1;
  }
  if (musl_strncmp(buf1, buf2, 8U) != 0) {
    status = 2;
  }
  if (musl_memcmp(buf1, buf2, 13U) >= 0) {
    status = 3;
  }

  for (iter = 0; iter < 5000; iter = iter + 1) {
    int c1 = musl_strcmp(buf1, buf2);
    int c2 = musl_strncmp(buf1, buf2, (size_t)((iter & 7) + 1));
    int c3 = musl_memcmp(buf1, s_alpha, 13U);
    digest = (digest * 31U) ^ (uint32_t)(c1 + 256) ^ (uint32_t)(c2 + 128) ^ (uint32_t)(c3 + 64);
  }

  emit_hex32(digest);
  return status;
}
