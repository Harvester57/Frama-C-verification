/* Deterministic ISO C99 entry harness for OSCS klib generic hash table (khash).
 * Uses verbatim /home/opam/corpus/oscs/khash/khash.h with guarded allocation checks.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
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
