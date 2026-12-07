/* b15: a key=value configuration parser. The raw configuration text is
 * untrusted (taint source); parsed settings that derive from it stay
 * tainted even after clamping, while built-in defaults, the parser's
 * structural constants and settings never written from the text do not. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define TEXT 64

struct settings {
  int port;
  int workers;
  int timeout;
  int log_level;   /* never present in the text: keeps its default */
  int version;     /* constant written by the program itself */
};

char raw[TEXT];
int cfg_port;
int cfg_workers;
int cfg_timeout;
int cfg_log_level;
int lines_seen;

static int parse_int(const char *s, int *pos)
{
  int v = 0;
  while (s[*pos] >= '0' && s[*pos] <= '9') {
    v = v * 10 + (s[*pos] - '0');
    (*pos)++;
  }
  return v;
}

static int clamp(int v, int lo, int hi)
{
  if (v < lo)
    return lo;
  if (v > hi)
    return hi;
  return v;
}

static void apply(struct settings *st, char key, int value)
{
  if (key == 'p')
    st->port = clamp(value, 1024, 65535);
  else if (key == 'w')
    st->workers = clamp(value, 1, 16);
  else
    st->timeout = clamp(value, 5, 300);
}

static int parse(const char *s, struct settings *st)
{
  int pos = 0, lines = 0;
  while (s[pos] != '\0') {
    char key = s[pos];
    pos += 2; /* skip "k=" */
    apply(st, key, parse_int(s, &pos));
    lines++;
    if (s[pos] == ';')
      pos++;
  }
  return lines;
}

int main(void)
{
  struct settings st;
  static const char text[] = "p=8080;w=64;t=2;p=99";

  st.port = 80;
  st.workers = 4;
  st.timeout = 30;
  st.log_level = 2;
  st.version = 3;

  memset(raw, 0, sizeof raw);
  memcpy(raw, text, sizeof text);
  /*@ taint raw[0 .. 63]; */

  lines_seen = parse(raw, &st);
  cfg_port = st.port;
  cfg_workers = st.workers;
  cfg_timeout = st.timeout;
  cfg_log_level = st.log_level;

  /*@ assert 1024 <= cfg_port <= 65535; */
  DROPIN_CHECK(1024 <= cfg_port && cfg_port <= 65535);
  /*@ assert 1 <= cfg_workers <= 16; */
  DROPIN_CHECK(1 <= cfg_workers && cfg_workers <= 16);
  /*@ assert 5 <= cfg_timeout <= 300; */
  DROPIN_CHECK(5 <= cfg_timeout && cfg_timeout <= 300);
  /*@ assert st.version == 3; */
  DROPIN_CHECK(st.version == 3);

  /*@ assert \tainted(cfg_port); */
  /*@ assert \tainted(cfg_workers); */
  /*@ assert \tainted(lines_seen); */
  /*@ assert !\tainted(st.version); */
  /*@ assert !\tainted(cfg_log_level); */

  printf("ORACLE cfg_port %d\n", cfg_port);
  printf("ORACLE cfg_workers %d\n", cfg_workers);
  printf("ORACLE cfg_timeout %d\n", cfg_timeout);
  printf("ORACLE cfg_log_level %d\n", cfg_log_level);
  printf("ORACLE lines_seen %d\n", lines_seen);
  return 0;
}
