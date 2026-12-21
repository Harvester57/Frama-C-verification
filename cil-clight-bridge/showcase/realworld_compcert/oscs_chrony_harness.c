/* Deterministic ISO C99 entry harness for OSCS chrony dynamic array (array.c).
 * Pairs with verbatim /home/opam/corpus/oscs/chrony/array.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "array.h"
#include "memory.h"

void *Malloc(size_t size) {
    void *p = malloc(size > 0U ? size : 1U);
    if (p == NULL) {
        exit(1);
    }
    return p;
}

void *Realloc2(void *ptr, size_t nmemb, size_t size) {
    void *p;
    if (nmemb == 0U || size == 0U) {
        return Malloc(1U);
    }
    if (nmemb > (size_t)65536U / size) {
        exit(1);
    }
    p = realloc(ptr, nmemb * size);
    if (p == NULL) {
        exit(1);
    }
    return p;
}

int main(void) {
    ARR_Instance arr;
    uint32_t v1 = 10U;
    uint32_t v2 = 20U;
    uint32_t v3 = 30U;
    uint32_t *p1;
    uint32_t *p2;
    uint32_t *p3;
    int rc = 0;

    arr = ARR_CreateInstance((unsigned int)sizeof(uint32_t));
    ARR_AppendElement(arr, &v1);
    ARR_AppendElement(arr, &v2);
    ARR_AppendElement(arr, &v3);
    if (ARR_GetSize(arr) != 3U) {
        rc |= 1;
    }
    p1 = (uint32_t *)ARR_GetElement(arr, 0U);
    p2 = (uint32_t *)ARR_GetElement(arr, 1U);
    p3 = (uint32_t *)ARR_GetElement(arr, 2U);
    if (*p1 != 10U || *p2 != 20U || *p3 != 30U) {
        rc |= 2;
    }
    ARR_SetSize(arr, 1U);
    if (ARR_GetSize(arr) != 1U) {
        rc |= 4;
    }
    ARR_DestroyInstance(arr);
    return rc;
}
