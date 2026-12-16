/* Deterministic ISO C99 entry harness for OSCS jsmn minimalist JSON parser.
 * Pairs with verbatim /home/opam/corpus/oscs/jsmn/jsmn.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include "jsmn.h"

int main(void) {
    static const char json_buf[36] = {
        '{', '"', 'k', '"', ':', '[', '1', ',', '2', ',', '3', ']', ',',
        '"', 'o', 'k', '"', ':', 't', 'r', 'u', 'e', ',',
        '"', 'n', '"', ':', 'n', 'u', 'l', 'l', '}', '\0', 0, 0, 0
    };
    jsmn_parser parser;
    jsmntok_t tokens[16];
    int count;

    jsmn_init(&parser);
    count = jsmn_parse(&parser, json_buf, 32U, tokens, 16U);
    if (count != 10) {
        return 1;
    }
    if (tokens[0].type != JSMN_OBJECT) {
        return 2;
    }
    if (tokens[1].type != JSMN_STRING) {
        return 2;
    }
    if (tokens[2].type != JSMN_ARRAY) {
        return 3;
    }
    if (tokens[2].size != 3) {
        return 3;
    }
    return 0;
}
