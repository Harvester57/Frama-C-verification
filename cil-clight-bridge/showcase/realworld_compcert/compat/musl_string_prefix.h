#ifndef REALWORLD_COMPCERT_MUSL_STRING_PREFIX_H
#define REALWORLD_COMPCERT_MUSL_STRING_PREFIX_H

/* Prefix header for compiling verbatim musl 1.2.5 string/memory TUs cleanly
 * under musl_* symbol names with both Frama-C and stock CompCert 3.18.
 */

#include <stddef.h>
#include <stdint.h>
#include <limits.h>
#include <string.h>

#undef weak_alias
#define weak_alias(old, new)
#ifndef hidden
#define hidden
#endif

int musl_memcmp(const void *, const void *, size_t);
int musl_strcmp(const char *, const char *);
int musl_strncmp(const char *, const char *, size_t);
size_t musl_strlen(const char *);
void *musl_memset(void *, int, size_t);
void *musl_memcpy(void *, const void *, size_t);
void *musl_memmove(void *, const void *, size_t);
void *musl_memchr(const void *, int, size_t);
char *musl_strchrnul(const char *, int);
char *musl_strchr(const char *, int);
char *musl_stpcpy(char *, const char *);
char *musl_strcpy(char *, const char *);
char *musl_stpncpy(char *, const char *, size_t);
char *musl_strncpy(char *, const char *, size_t);
char *musl_strncat(char *, const char *, size_t);

#define memcmp musl_memcmp
#define strcmp musl_strcmp
#define strncmp musl_strncmp
#define memset musl_memset
#define memcpy musl_memcpy
#define memmove musl_memmove
#define memchr musl_memchr
#define __strchrnul musl_strchrnul
#define strchrnul musl_strchrnul
#define strchr musl_strchr
#define __stpcpy musl_stpcpy
#define stpcpy musl_stpcpy
#define strcpy musl_strcpy
#define __stpncpy musl_stpncpy
#define stpncpy musl_stpncpy
#define strncpy musl_strncpy
#define strncat musl_strncat

#endif /* REALWORLD_COMPCERT_MUSL_STRING_PREFIX_H */
