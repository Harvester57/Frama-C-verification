/* b07: a table-free lexer written as an explicit state machine. It scans a
 * fixed source text for identifiers, decimal numbers, operators and line
 * comments, and keeps per-class counters and a running sum of the numbers. */
#include <stdio.h>
#include "bench.h"

enum state { S_START, S_IDENT, S_NUMBER, S_SLASH, S_COMMENT };

int ident_count;
int number_count;
int op_count;
int comment_count;
long number_sum;

static const char source[] =
    "x1 = 42 + y_2 * 7; // init\n"
    "Count = Count + 105 / 5;\n"
    "z=x1-3|1 // done\n";

static int is_alpha(char c)
{
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static int is_digit(char c) { return c >= '0' && c <= '9'; }

static int is_op(char c)
{
  return c == '=' || c == '+' || c == '-' || c == '*' || c == ';' || c == '|';
}

static void lex(const char *s)
{
  enum state st = S_START;
  long cur = 0;
  int i = 0;
  char c;
  for (;;) {
    c = s[i];
    if (c == '\0')
      return;
    switch (st) {
    case S_START:
      if (is_alpha(c)) {
        st = S_IDENT;
        ident_count++;
      } else if (is_digit(c)) {
        st = S_NUMBER;
        cur = c - '0';
        number_count++;
      } else if (c == '/') {
        st = S_SLASH;
      } else if (is_op(c)) {
        op_count++;
      }
      i++;
      break;
    case S_IDENT:
      if (is_alpha(c) || is_digit(c))
        i++;
      else
        st = S_START;
      break;
    case S_NUMBER:
      if (is_digit(c)) {
        cur = cur * 10 + (c - '0');
        i++;
      } else {
        number_sum += cur;
        st = S_START;
      }
      break;
    case S_SLASH:
      if (c == '/') {
        st = S_COMMENT;
        comment_count++;
        i++;
      } else {
        op_count++;
        st = S_START;
      }
      break;
    case S_COMMENT:
      if (c == '\n')
        st = S_START;
      i++;
      break;
    }
  }
}

int main(void)
{
  lex(source);
  /*@ assert ident_count == 6; */
  DROPIN_CHECK(ident_count == 6);
  /*@ assert number_count == 6; */
  DROPIN_CHECK(number_count == 6);
  /*@ assert comment_count >= 1; */
  DROPIN_CHECK(comment_count >= 1);
  /*@ assert number_sum > 0; */
  DROPIN_CHECK(number_sum > 0);
  /*@ assert op_count + ident_count >= number_count; */
  DROPIN_CHECK(op_count + ident_count >= number_count);

  printf("ORACLE ident_count %d\n", ident_count);
  printf("ORACLE number_count %d\n", number_count);
  printf("ORACLE op_count %d\n", op_count);
  printf("ORACLE comment_count %d\n", comment_count);
  printf("ORACLE number_sum %ld\n", number_sum);
  return 0;
}
