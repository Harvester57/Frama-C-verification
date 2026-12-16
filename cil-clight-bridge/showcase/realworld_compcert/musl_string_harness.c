/* Deterministic ISO C99 entry harness for musl 1.2.5 string/memory library TUs.
 * Pairs with verbatim /home/opam/corpus/musl/src/string/{memcmp,strcmp,strncmp,strncat}.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>

int musl_memcmp(const void *vl, const void *vr, size_t n);
int musl_strcmp(const char *l, const char *r);
int musl_strncmp(const char *l, const char *r, size_t n);
char *musl_strncat(char *d, const char *s, size_t n);

int main(void) {
    unsigned char buf1[8] = { 0x10U, 0x20U, 0x30U, 0x40U, 0x50U, 0x60U, 0x70U, 0x80U };
    unsigned char buf2[8] = { 0x10U, 0x20U, 0x30U, 0x40U, 0x50U, 0x60U, 0x70U, 0x80U };
    unsigned char buf3[8] = { 0x10U, 0x20U, 0x30U, 0x41U, 0x50U, 0x60U, 0x70U, 0x80U };
    char s1[12] = { 'f', 'r', 'a', 'm', 'a', '-', 'c', '\0', 0, 0, 0, 0 };
    char s2[12] = { 'f', 'r', 'a', 'm', 'a', '-', 'x', '\0', 0, 0, 0, 0 };
    char dst[24] = { 'v', 'e', 'r', 'i', 'f', '\0', 0, 0, 0, 0, 0, 0,
                     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
    int rc = 0;

    if (musl_memcmp(buf1, buf2, 8U) != 0) {
        rc |= 1;
    }
    if (musl_memcmp(buf1, buf3, 8U) >= 0) {
        rc |= 2;
    }
    if (musl_strcmp(s1, s2) >= 0) {
        rc |= 4;
    }
    if (musl_strncmp(s1, s2, 6U) != 0) {
        rc |= 8;
    }
    (void)musl_strncat(dst, s1, 7U);
    if (musl_strncmp(dst, s1, 1U) == 0) {
        rc |= 16;
    }
    return rc;
}
