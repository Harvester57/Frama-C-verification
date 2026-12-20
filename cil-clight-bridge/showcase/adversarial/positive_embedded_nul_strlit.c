/* Positive embedded-NUL string literal regression check: exercises both
   (a) a hoisted narrow string literal pointer global with leading/interior NUL
       bytes (`static const char *token_char_map = "\0\0\0\1\0\1";`) and
   (b) a non-hoisted aligned byte array global initialized from a string literal
       with a leading NUL byte and trailing zero padding
       (`static const char ALIGNED(16) ranges2[16] = "\000\040\177\177";`).
   Mirrors the picohttpparser.c global initializer patterns; must certify
   end-to-end through fc-certc with bridge=OK and execute with exit code 0. */
#include <stdint.h>

#define ALIGNED(n) __attribute__((aligned(n)))

static const char *token_char_map = "\0\0\0\1\0\1";

static uint32_t probe_embedded_nul_tables(void) {
  static const char ALIGNED(16) ranges2[16] = "\000\040\177\177";
  uint32_t acc = 0u;
  int i = 0;
  for (i = 0; i < 6; i++) {
    acc = acc * 31u + (uint32_t)(unsigned char)token_char_map[i];
  }
  for (i = 0; i < 16; i++) {
    acc = acc * 17u + (uint32_t)(unsigned char)ranges2[i];
  }
  return acc;
}

int main(void) {
  uint32_t r = probe_embedded_nul_tables();
  uint32_t expected = 0u;
  expected = (expected * 31u + 0u);
  expected = (expected * 31u + 0u);
  expected = (expected * 31u + 0u);
  expected = (expected * 31u + 1u);
  expected = (expected * 31u + 0u);
  expected = (expected * 31u + 1u);
  expected = (expected * 17u + 0u);
  expected = (expected * 17u + 32u);
  expected = (expected * 17u + 127u);
  expected = (expected * 17u + 127u);
  int i = 0;
  for (i = 4; i < 16; i++) {
    expected = expected * 17u;
  }
  if (r != expected) {
    return 1;
  }
  return 0;
}
