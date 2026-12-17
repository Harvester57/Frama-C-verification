/* Deterministic ISO C99 entry harness for Mbed TLS v3.6.2 platform abstraction core.
 * Pairs with verbatim /home/opam/corpus/mbedtls/library/platform.c.
 * Uses a deterministic, statically-bounded 8-byte-aligned ISO C99 pool registered via
 * mbedtls_platform_set_calloc_free so Eva proves 0 alarms with zero __fc_builtin.h calls.
 */
#include <stddef.h>
#include <stdint.h>

#include "mbedtls/platform.h"

static uint64_t g_mbed_pool[64];
static size_t g_mbed_words = 0U;

static void *mbed_pool_calloc(size_t nmemb, size_t size) {
    void *p = NULL;
    size_t total;
    size_t words;
    size_t i;
    if (nmemb != 0U) {
        if (size != 0U) {
            if (nmemb <= sizeof(g_mbed_pool) / size) {
                total = nmemb * size;
                words = (total + 7U) / 8U;
                if (words <= 64U - g_mbed_words) {
                    p = (void *)&g_mbed_pool[g_mbed_words];
                    for (i = 0U; i < words; i++) {
                        g_mbed_pool[g_mbed_words + i] = 0ULL;
                    }
                    g_mbed_words = g_mbed_words + words;
                }
            }
        }
    }
    return p;
}

static void mbed_pool_free(void *ptr) {
    (void)ptr;
}

static void *(*g_mbed_alloc_fn)(size_t, size_t) = &mbed_pool_calloc;
static void (*g_mbed_free_fn)(void *) = &mbed_pool_free;

int main(void) {
    void *raw;
    uint32_t *buf;
    size_t i;
    uint32_t sum = 0U;
    int rc = 0;

    if (mbedtls_platform_setup(NULL) != 0) {
        rc |= 1;
    }
    if (mbedtls_platform_set_calloc_free(g_mbed_alloc_fn, g_mbed_free_fn) != 0) {
        rc |= 2;
    }

    raw = mbedtls_calloc(8ULL, sizeof(uint32_t));
    if (raw == NULL) {
        rc |= 4;
    } else {
        buf = (uint32_t *)raw;
        for (i = 0ULL; i < 8ULL; i++) {
            buf[i] = (uint32_t)(i + 1ULL);
        }
        for (i = 0ULL; i < 8ULL; i++) {
            sum = sum + buf[i];
        }
        if (sum != 36U) {
            rc |= 8;
        }
        mbedtls_free(raw);
    }

    mbedtls_platform_teardown(NULL);
    return rc;
}
