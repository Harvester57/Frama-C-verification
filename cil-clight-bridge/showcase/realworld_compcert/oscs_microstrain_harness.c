/* Deterministic ISO C99 entry harness for OSCS Microstrain MIPSDK byteswap utilities.
 * Pairs with verbatim /home/opam/corpus/oscs/microstrain/MIPSDK/C/Utilities/Source/byteswap_utilities.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>

#include "byteswap_utilities.h"

int main(void) {
    u8 src[4] = { 0x11U, 0x22U, 0x33U, 0x44U };
    u8 dst[4] = { 0U, 0U, 0U, 0U };
    u8 buf[4] = { 0xAAU, 0xBBU, 0xCCU, 0xDDU };
    int rc = 0;

    byteswap((void *)src, (void *)dst, 4U);
    if (dst[0] != 0x44U) {
        rc |= 1;
    }
    if (dst[1] != 0x33U) {
        rc |= 1;
    }
    if (dst[2] != 0x22U) {
        rc |= 1;
    }
    if (dst[3] != 0x11U) {
        rc |= 1;
    }

    byteswap(NULL, (void *)dst, 4U);
    byteswap((void *)src, NULL, 4U);

    byteswap_inplace((void *)buf, 4U);
    if (buf[0] != 0xDDU) {
        rc |= 2;
    }
    if (buf[1] != 0xCCU) {
        rc |= 2;
    }
    if (buf[2] != 0xBBU) {
        rc |= 2;
    }
    if (buf[3] != 0xAAU) {
        rc |= 2;
    }

    byteswap_inplace((void *)buf, 4U);
    if (buf[0] != 0xAAU) {
        rc |= 4;
    }
    if (buf[3] != 0xDDU) {
        rc |= 4;
    }

    return rc;
}
