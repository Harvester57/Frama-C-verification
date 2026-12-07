/* b05: text processing on fixed-size buffers: word splitting, in-place
 * reversal, case folding, a run-length encoder and a djb2 string hash. */
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define BUF 96
#define MAXW 16

int word_count;
int longest_word;
int rle_length;
unsigned hash_value;
int upper_count;

static const char text[] =
    "the quick brown fox jumps over the lazy dog  and  aaabbbcccd zzz ";

static int split_words(const char *s, int starts[], int lens[], int maxw)
{
  int i = 0, n = 0;
  while (s[i] != '\0' && n < maxw) {
    while (s[i] == ' ')
      i++;
    if (s[i] == '\0')
      break;
    starts[n] = i;
    while (s[i] != '\0' && s[i] != ' ')
      i++;
    lens[n] = i - starts[n];
    n++;
  }
  return n;
}

static void reverse(char *s, int len)
{
  char *p = s, *q = s + len - 1;
  while (p < q) {
    char t = *p;
    *p++ = *q;
    *q-- = t;
  }
}

static int to_upper(char *s)
{
  int changed = 0;
  for (; *s != '\0'; s++)
    if (*s >= 'a' && *s <= 'z') {
      *s = (char)(*s - 'a' + 'A');
      changed++;
    }
  return changed;
}

static int rle_encode(const char *s, char *out, int cap)
{
  int i = 0, o = 0;
  while (s[i] != '\0' && o + 2 < cap) {
    char c = s[i];
    int run = 1;
    while (s[i + run] == c && run < 9)
      run++;
    out[o++] = (char)('0' + run);
    out[o++] = c;
    i += run;
  }
  out[o] = '\0';
  return o;
}

static unsigned djb2(const char *s)
{
  unsigned h = 5381u;
  while (*s != '\0')
    h = h * 33u + (unsigned char)*s++;
  return h;
}

int main(void)
{
  char buf[BUF], enc[2 * BUF];
  int starts[MAXW], lens[MAXW];
  int i, len;

  len = (int)strlen(text);
  /*@ assert len < BUF; */
  DROPIN_CHECK(len < BUF);
  memcpy(buf, text, (size_t)len + 1);

  word_count = split_words(buf, starts, lens, MAXW);
  /*@ assert 0 <= word_count <= MAXW; */
  DROPIN_CHECK(0 <= word_count && word_count <= MAXW);
  for (i = 0; i < word_count; i++) {
    if (lens[i] > longest_word)
      longest_word = lens[i];
    reverse(buf + starts[i], lens[i]);
  }
  /*@ assert longest_word <= len; */
  DROPIN_CHECK(longest_word <= len);
  /*@ assert buf[0] == 'e'; */
  DROPIN_CHECK(buf[0] == 'e');

  upper_count = to_upper(buf);
  /*@ assert upper_count <= len; */
  DROPIN_CHECK(upper_count <= len);
  rle_length = rle_encode(text, enc, (int)sizeof enc);
  /*@ assert rle_length % 2 == 0; */
  DROPIN_CHECK(rle_length % 2 == 0);
  hash_value = djb2(buf) ^ djb2(enc);

  printf("ORACLE word_count %d\n", word_count);
  printf("ORACLE longest_word %d\n", longest_word);
  printf("ORACLE rle_length %d\n", rle_length);
  printf("ORACLE hash_value %u\n", hash_value);
  printf("ORACLE upper_count %d\n", upper_count);
  return 0;
}
