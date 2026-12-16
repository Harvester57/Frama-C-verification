/* Deterministic ISO C99 entry harness for OSCS klib generic hash table (khash).
 * Uses verbatim /home/opam/corpus/oscs/khash/khash.h with a deterministic,
 * statically-bounded ISO C99 pool allocator (via khash.h's kcalloc/kmalloc/
 * krealloc/kfree hooks) so Eva proves zero memory/initialization alarms.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>

static uint64_t kh_pool[128];
static size_t kh_pool_words = 0U;
static void *kh_blk_ptr[16];
static size_t kh_blk_sz[16];
static size_t kh_blk_cnt = 0U;

static void *kh_pool_alloc(size_t n) {
    size_t words;
    size_t i;
    void *p = NULL;
    if (n != 0U) {
        if (n <= sizeof(kh_pool)) {
            words = (n + 7U) / 8U;
            if (words <= 128U - kh_pool_words) {
                if (kh_blk_cnt < 16U) {
                    p = (void *)&kh_pool[kh_pool_words];
                    for (i = 0U; i < words; i++) {
                        kh_pool[kh_pool_words + i] = 0ULL;
                    }
                    kh_blk_ptr[kh_blk_cnt] = p;
                    kh_blk_sz[kh_blk_cnt] = n;
                    kh_blk_cnt = kh_blk_cnt + 1U;
                    kh_pool_words = kh_pool_words + words;
                }
            }
        }
    }
    return p;
}

static void *kh_pool_calloc(size_t nmemb, size_t size) {
    void *p = NULL;
    if (nmemb != 0U) {
        if (size != 0U) {
            if (nmemb <= sizeof(kh_pool) / size) {
                p = kh_pool_alloc(nmemb * size);
            }
        }
    }
    return p;
}

static void *kh_pool_realloc(void *ptr, size_t n) {
    void *q = kh_pool_alloc(n);
    size_t i;
    size_t j;
    if (q != NULL) {
        if (ptr != NULL) {
            for (i = 0U; i < kh_blk_cnt; i++) {
                if (kh_blk_ptr[i] == ptr) {
                    size_t copy_n = n;
                    unsigned char *dst = (unsigned char *)q;
                    const unsigned char *src = (const unsigned char *)ptr;
                    if (kh_blk_sz[i] < copy_n) {
                        copy_n = kh_blk_sz[i];
                    }
                    for (j = 0U; j < copy_n; j++) {
                        dst[j] = src[j];
                    }
                }
            }
        }
    }
    return q;
}

static void kh_pool_free(void *ptr) {
    (void)ptr;
}

#define kcalloc(N, Z) kh_pool_calloc((N), (Z))
#define kmalloc(Z) kh_pool_alloc((Z))
#define krealloc(P, Z) kh_pool_realloc((P), (Z))
#define kfree(P) kh_pool_free((P))

#include "khash.h"

KHASH_MAP_INIT_INT(32, char)

int main(void) {
    int ret = 0;
    int rc = 0;
    khiter_t k;
    khash_t(32) *h = kh_init(32);

    if (h == NULL) {
        return 0;
    }
    k = kh_put(32, h, 5U, &ret);
    if (ret >= 0 && k < kh_end(h) && h->vals != NULL) {
        kh_value(h, k) = 10;
    }
    k = kh_get(32, h, 10U);
    if (k != kh_end(h)) {
        rc |= 1;
    }
    k = kh_get(32, h, 5U);
    if (k < kh_end(h) && h->vals != NULL) {
        if (kh_value(h, k) != 10) {
            rc |= 2;
        }
        kh_del(32, h, k);
    }
    kh_destroy(32, h);
    return rc;
}
