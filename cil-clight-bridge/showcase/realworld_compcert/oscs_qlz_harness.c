/* Deterministic ISO C99 entry harness for OSCS QuickLZ compression library.
 * Pairs with verbatim /home/opam/corpus/oscs/qlz/quicklz.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <string.h>
#include "quicklz.h"

static qlz_state_compress g_qlz_compress_state;
static qlz_state_decompress g_qlz_decompress_state;

int main(void) {
    unsigned char src[64];
    char compressed[64 + 400];
    unsigned char restored[64];
    size_t i;
    size_t c_len;
    size_t d_len;

    for (i = 0U; i < sizeof(src); i++) {
        src[i] = (unsigned char)('A' + (i % 8U));
        restored[i] = 0U;
    }
    memset(&g_qlz_compress_state, 0, sizeof(g_qlz_compress_state));
    memset(&g_qlz_decompress_state, 0, sizeof(g_qlz_decompress_state));

    c_len = qlz_compress(src, compressed, sizeof(src), &g_qlz_compress_state);
    if (c_len == 0U) {
        return 1;
    }
    if (c_len > sizeof(compressed)) {
        return 1;
    }
    if (qlz_size_compressed(compressed) != c_len) {
        return 2;
    }
    if (qlz_size_decompressed(compressed) != sizeof(src)) {
        return 3;
    }
    d_len = qlz_decompress(compressed, restored, &g_qlz_decompress_state);
    if (d_len != sizeof(src)) {
        return 4;
    }
    if (memcmp(src, restored, sizeof(src)) != 0) {
        return 5;
    }
    return 0;
}
