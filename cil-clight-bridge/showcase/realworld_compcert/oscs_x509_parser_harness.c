/* Deterministic ISO C99 entry harness for ANSSI OSCS x509-parser.
 * Pairs with verbatim /home/opam/corpus/oscs/x509-parser/src/x509-parser.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stdint.h>
#include "x509-parser.h"

int main(void) {
    /* Minimal DER SEQUENCE framing to exercise ASN.1 header parsing cleanly
     * without heap allocation or filesystem I/O.
     */
    static const u8 sample_der[12] = {
        0x30U, 0x0AU,
        0x30U, 0x04U, 0x02U, 0x02U, 0x01U, 0x02U,
        0x03U, 0x02U, 0x00U, 0x00U
    };
    u16 eaten = 0U;
    int rc = parse_x509_cert_relaxed(sample_der, (u16)sizeof(sample_der), &eaten);

    if (eaten > (u16)sizeof(sample_der)) {
        return 1;
    }
    if (rc == 0) {
        return 0;
    }
    return 0;
}
