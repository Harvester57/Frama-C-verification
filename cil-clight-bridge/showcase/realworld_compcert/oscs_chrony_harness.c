/* Deterministic ISO C99 entry harness for OSCS chrony internal MD5 crypto core.
 * Pairs with verbatim /home/opam/corpus/oscs/chrony/hash_intmd5.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>

#include "hash.h"

int main(void) {
    unsigned char msg[3] = { 'a', 'b', 'c' };
    unsigned char part1[1] = { 'a' };
    unsigned char part2[2] = { 'b', 'c' };
    unsigned char expected[16] = {
        0x90U, 0x01U, 0x50U, 0x98U, 0x3cU, 0xd2U, 0x4fU, 0xb0U,
        0xd6U, 0x96U, 0x3fU, 0x7dU, 0x28U, 0xe1U, 0x7fU, 0x72U
    };
    unsigned char out1[16];
    unsigned char out2[16];
    unsigned int len1;
    unsigned int len2;
    int id;
    unsigned int i;
    int rc = 0;

    id = HSH_GetHashId("MD5");
    if (id != 0) {
        rc |= 1;
    }
    if (HSH_GetHashId("UNKNOWN") != -1) {
        rc |= 2;
    }

    len1 = HSH_Hash(id, msg, 3U, NULL, 0U, out1, 16U);
    if (len1 != 16U) {
        rc |= 4;
    } else {
        for (i = 0U; i < 16U; i++) {
            if (out1[i] != expected[i]) {
                rc |= 8;
            }
        }
    }

    len2 = HSH_Hash(id, part1, 1U, part2, 2U, out2, 16U);
    if (len2 != 16U) {
        rc |= 16;
    } else {
        for (i = 0U; i < 16U; i++) {
            if (out2[i] != expected[i]) {
                rc |= 32;
            }
        }
    }

    HSH_Finalise();
    return rc;
}
