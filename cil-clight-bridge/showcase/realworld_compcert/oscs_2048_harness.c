/* Deterministic ISO C99 entry harness for OSCS 2048 game logic.
 * Pairs with verbatim /home/opam/corpus/oscs/2048/2048.c (compiled with
 * -Dmain=game2048_cli_main so this harness owns main()).
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stdbool.h>
#include <stdint.h>

extern bool slideArray(uint8_t array[4]);
extern void rotateBoard(uint8_t board[4][4]);
extern bool moveUp(uint8_t board[4][4]);
extern bool moveLeft(uint8_t board[4][4]);
extern uint8_t countEmpty(uint8_t board[4][4]);
extern bool gameEnded(uint8_t board[4][4]);

#undef main
int main(void) {
    uint8_t board[4][4] = {
        { 1U, 1U, 0U, 0U },
        { 0U, 2U, 2U, 0U },
        { 0U, 0U, 1U, 1U },
        { 0U, 0U, 0U, 0U }
    };
    uint8_t row[4] = { 1U, 0U, 1U, 2U };
    int rc = 0;

    if (!slideArray(row)) {
        rc |= 1;
    }
    if (row[0] != 2U) {
        rc |= 2;
    }
    if (row[1] != 2U) {
        rc |= 2;
    }
    if (!moveUp(board)) {
        rc |= 4;
    }
    rotateBoard(board);
    (void)moveLeft(board);
    if (countEmpty(board) == 0U) {
        rc |= 8;
    }
    if (gameEnded(board)) {
        rc |= 16;
    }
    return rc;
}
