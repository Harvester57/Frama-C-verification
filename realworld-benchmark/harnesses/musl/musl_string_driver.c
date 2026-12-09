#include <stddef.h>
#include <stdint.h>
#include <limits.h>
#include <string.h>
#include "__fc_builtin.h"

/* Disable GNU alias/weak attributes and rename symbols cleanly into musl_* */
#undef weak_alias
#define weak_alias(old, new)
#define hidden
#define __strchrnul musl_strchrnul
#define __stpncpy musl_stpncpy

/* Include musl string implementations under musl_* symbol names */
#define memcpy musl_memcpy
#include "src/string/memcpy.c"
#undef memcpy

#define memmove musl_memmove
#define memcpy musl_memcpy
#include "src/string/memmove.c"
#undef memcpy
#undef memmove

#define memset musl_memset
#include "src/string/memset.c"
#undef memset

#define memcmp musl_memcmp
#include "src/string/memcmp.c"
#undef memcmp

#define memchr musl_memchr
#include "src/string/memchr.c"
#undef memchr

#define strlen musl_strlen
#include "src/string/strlen.c"
#undef strlen

#define strchrnul musl_strchrnul
#include "src/string/strchrnul.c"
#undef strchrnul

#define strchr musl_strchr
#include "src/string/strchr.c"
#undef strchr

#define strcmp musl_strcmp
#include "src/string/strcmp.c"
#undef strcmp

#define strncmp musl_strncmp
#include "src/string/strncmp.c"
#undef strncmp

#define stpcpy musl_stpcpy
#define __stpcpy musl_stpcpy
#include "src/string/stpcpy.c"
#undef __stpcpy
#undef stpcpy

#define strcpy musl_strcpy
#define __stpcpy musl_stpcpy
#include "src/string/strcpy.c"
#undef __stpcpy
#undef strcpy

#define stpncpy musl_stpncpy
#include "src/string/stpncpy.c"
#undef stpncpy

#define strncpy musl_strncpy
#include "src/string/strncpy.c"
#undef strncpy

#define strncat musl_strncat
#define strlen musl_strlen
#include "src/string/strncat.c"
#undef strlen
#undef strncat

#define strcspn musl_strcspn
#define strchrnul musl_strchrnul
#define memset musl_memset
#include "src/string/strcspn.c"
#undef memset
#undef strchrnul
#undef strcspn

#define strspn musl_strspn
#define memset musl_memset
#include "src/string/strspn.c"
#undef memset
#undef strspn

#define strstr musl_strstr
#define strchr musl_strchr
#define memcmp musl_memcmp
#include "src/string/strstr.c"
#undef memcmp
#undef strchr
#undef strstr

/*@
  requires n <= 32;
  requires \valid(dst + (0 .. n - 1));
  requires \valid_read(src + (0 .. n - 1));
  requires \separated(dst + (0 .. n - 1), src + (0 .. n - 1));
  assigns dst[0 .. n - 1] \from src[0 .. n - 1];
  ensures \forall integer k; 0 <= k < n ==> dst[k] == src[k];
*/
static void verified_copy_bytes(unsigned char *dst, const unsigned char *src, size_t n) {
  size_t i;
  /*@
    loop invariant 0 <= i <= n;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == src[k];
    loop assigns i, dst[0 .. n - 1];
    loop variant n - i;
  */
  for (i = 0; i < n; i++) {
    dst[i] = src[i];
  }
}

int main(void) {
  unsigned char buf1[32];
  unsigned char buf2[32];
  char s1[32] = "frama-c-verified-musl";
  char s2[32] = "verified";
  char dst[64];
  size_t n = (size_t)Frama_C_interval(0, 24);
  int rc = 0;

  Frama_C_make_unknown((char *)buf1, sizeof(buf1));
  musl_memset(buf2, 0xA5, sizeof(buf2));
  musl_memcpy(buf2, buf1, n);
  musl_memmove(buf2 + 4, buf2, n <= 20 ? n : 20);
  rc += musl_memcmp(buf1, buf2, 8);
  rc += (musl_memchr(buf2, 0xA5, sizeof(buf2)) != NULL);

  musl_strcpy(dst, s1);
  musl_strncat(dst, s2, 16);
  rc += (int)musl_strlen(dst);
  rc += (musl_strchr(dst, 'v') != NULL);
  rc += (musl_strstr(dst, "verified") != NULL);
  rc += musl_strcmp(s1, s2);
  rc += musl_strncmp(s1, dst, 8);
  rc += (int)musl_strcspn(s1, "-");
  rc += (int)musl_strspn(s1, "abcdefmr-");

  musl_strncpy(dst, s2, 12);
  verified_copy_bytes(buf2, buf1, n);
  return rc;
}
