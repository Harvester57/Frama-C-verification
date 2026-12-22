/* Deterministic ISO C99 entry harness for OSCS 2048 game logic.
 * Pairs with verbatim /home/opam/corpus/oscs/2048/2048.c (compiled with
 * -Dmain=game2048_cli_main and dead-CLI POSIX stub macros so this harness
 * owns main() and every unreached POSIX terminal/RNG symbol in 2048.c is
 * closed within the certified Multi-TU boundary while printf/snprintf/strlen/exit
 * remain validated through the audited Rocq extern catalogue).
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#define _XOPEN_SOURCE 500
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <signal.h>

extern bool slideArray(uint8_t array[4]);
extern void rotateBoard(uint8_t board[4][4]);
extern bool moveUp(uint8_t board[4][4]);
extern bool moveLeft(uint8_t board[4][4]);
extern uint8_t countEmpty(uint8_t board[4][4]);
extern bool gameEnded(uint8_t board[4][4]);

/* Deterministic stubs for unreached terminal/RNG calls inside game2048_cli_main. */
int game2048_cli_getchar(void) { return 'q'; }
int game2048_cli_rand(void) { return 0; }
void game2048_cli_srand(unsigned int seed) { (void)seed; }
int game2048_cli_usleep(useconds_t usec) { (void)usec; return 0; }
int game2048_cli_tcgetattr(int fd, struct termios *t) { (void)fd; (void)t; return 0; }
int game2048_cli_tcsetattr(int fd, int act, const struct termios *t) { (void)fd; (void)act; (void)t; return 0; }
time_t game2048_cli_time(time_t *tloc) {
    if (tloc != NULL) {
        *tloc = (time_t)0;
    }
    return (time_t)0;
}
void (*game2048_cli_signal(int sig, void (*func)(int)))(int) {
    (void)sig;
    return func;
}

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
