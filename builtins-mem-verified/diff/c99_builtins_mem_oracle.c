/* Real C99 ground-truth oracle for BuiltinsMem_core verification.
 *
 * Purpose
 * -------
 * Executes concrete, strictly UB-free ISO C99 memory, string, wide-string,
 * and dynamic-allocation operations (memcpy, memmove, memset, strlen, strnlen,
 * memchr, strchr, wcslen, wcschr, wmemchr, malloc, calloc, free, realloc)
 * and prints a deterministic trace of every effect and observed result.
 *
 * Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror,
 * plus -fsanitize=address,undefined; all builds print bit-identical output.
 * No arguments, no environment dependence, no pointer values printed.
 * Only ISO C99 headers: <stddef.h>, <stdint.h>, <stdio.h>, <stdlib.h>,
 * <string.h>, <wchar.h>.
 *
 * Trace format (one item per line, single spaces, decimal integers):
 *   H_WCHAR <sizeof_wchar> <wchar_is_signed_0_or_1>
 *   S <scenario_id> <tag>
 *   B <base> <size_bytes> <G|L|H|C>
 *   WB <base> <byte_off> <byte_val_0_255>
 *   WW <base> <byte_off> <wchar_val>
 *   MS <base> <byte_off> <c_int_arg> <nbytes>
 *   MC <dbase> <doff> <sbase> <soff> <nbytes>
 *   MM <dbase> <doff> <sbase> <soff> <nbytes>
 *   R <base> <byte_off> <byte_val_0_255|U>
 *   SL <base> <byte_off> <expected_len>
 *   SNL <base> <byte_off> <limit> <expected_len>
 *   SC <base> <byte_off> <c_int_arg> <found_byte_off|-1>
 *   MCH <base> <byte_off> <c_int_arg> <nbytes> <found_byte_off|-1>
 *   WL <base> <byte_off> <expected_wlen>
 *   WC <base> <byte_off> <wc_val> <found_byte_off|-1>
 *   WM <base> <byte_off> <wc_val> <nwchars> <found_byte_off|-1>
 *   RL <new_base> <old_base_or_0> <new_size_bytes>
 *   F <base_or_0>
 *   E
 */

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#define MAX_OBJS 32
#define MAX_OBJ_SIZE 256

/* ------------------------------------------------------------------------
 * Deterministic PRNG (xorshift64)
 * ------------------------------------------------------------------------ */

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t rnd64(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

static size_t rnd_below(size_t n) {
  return (size_t)(rnd64() % (uint64_t)n);
}

static unsigned char rnd_byte(void) {
  switch (rnd_below(8)) {
    case 0: return 0x00u;
    case 1: return 0x01u;
    case 2: return 0x42u;
    case 3: return 0x7fu;
    case 4: return 0x80u;
    case 5: return 0xffu;
    default: return (unsigned char)(rnd64() & 0xffu);
  }
}

/* Pure ISO C99 reference strnlen via memchr (strnlen is POSIX, not C99). */
static size_t c99_strnlen(const char *s, size_t maxlen) {
  const void *p = memchr(s, '\0', maxlen);
  if (p == NULL) {
    return maxlen;
  }
  return (size_t)((const char *)p - s);
}

/* ------------------------------------------------------------------------
 * Tracked object table (guards UB-freedom of the generator itself)
 * ------------------------------------------------------------------------ */

typedef struct {
  int live;
  char kind; /* 'G', 'L', 'H', 'C' */
  size_t size;
  unsigned char *ptr;
  unsigned char init[MAX_OBJ_SIZE];
} Obj;

static Obj objs[MAX_OBJS];
static int next_base_id = 1;
static int scen_id = 0;

/* Static backing stores for global objects inside scenarios */
static unsigned char global_pool[4][MAX_OBJ_SIZE];
static int global_pool_used = 0;

static void die(const char *msg) {
  fprintf(stderr, "ORACLE INTERNAL ERROR: %s\n", msg);
  exit(2);
}

static Obj *get_obj(int base) {
  if (base < 1 || base >= next_base_id || base >= MAX_OBJS) {
    die("base id out of range");
  }
  if (!objs[base].live) {
    die("access to dead base");
  }
  return &objs[base];
}

static void scen_begin(const char *tag) {
  int i;
  scen_id++;
  next_base_id = 1;
  global_pool_used = 0;
  for (i = 0; i < MAX_OBJS; i++) {
    objs[i].live = 0;
    objs[i].ptr = NULL;
    objs[i].size = 0;
    memset(objs[i].init, 0, sizeof(objs[i].init));
  }
  printf("S %d %s\n", scen_id, tag);
}

static void op_free(int base) {
  if (base == 0) {
    free(NULL);
    printf("F 0\n");
    return;
  }
  Obj *o = get_obj(base);
  if (o->kind != 'H' && o->kind != 'C') {
    die("free on non-heap base");
  }
  free(o->ptr);
  o->ptr = NULL;
  o->live = 0;
  printf("F %d\n", base);
}

static void scen_end(void) {
  int i;
  for (i = 1; i < next_base_id; i++) {
    if (objs[i].live && (objs[i].kind == 'H' || objs[i].kind == 'C')) {
      op_free(i);
    } else if (objs[i].live) {
      objs[i].live = 0;
      objs[i].ptr = NULL;
    }
  }
  printf("E\n");
}

static int decl_global(size_t size) {
  int id = next_base_id++;
  if (id >= MAX_OBJS || size == 0 || size > MAX_OBJ_SIZE || global_pool_used >= 4) {
    die("decl_global overflow");
  }
  unsigned char *p = global_pool[global_pool_used++];
  memset(p, 0, size);
  objs[id].live = 1;
  objs[id].kind = 'G';
  objs[id].size = size;
  objs[id].ptr = p;
  memset(objs[id].init, 1, size);
  printf("B %d %lu G\n", id, (unsigned long)size);
  return id;
}

static int decl_local(unsigned char *buf, size_t size) {
  int id = next_base_id++;
  if (id >= MAX_OBJS || size == 0 || size > MAX_OBJ_SIZE) {
    die("decl_local overflow");
  }
  objs[id].live = 1;
  objs[id].kind = 'L';
  objs[id].size = size;
  objs[id].ptr = buf;
  memset(objs[id].init, 0, size);
  printf("B %d %lu L\n", id, (unsigned long)size);
  return id;
}

static int op_malloc(size_t size) {
  int id = next_base_id++;
  if (id >= MAX_OBJS || size > MAX_OBJ_SIZE) {
    die("op_malloc overflow");
  }
  unsigned char *p = (unsigned char *)malloc(size);
  if (size > 0 && p == NULL) {
    die("malloc returned NULL");
  }
  objs[id].live = 1;
  objs[id].kind = 'H';
  objs[id].size = size;
  objs[id].ptr = p;
  memset(objs[id].init, 0, MAX_OBJ_SIZE);
  printf("B %d %lu H\n", id, (unsigned long)size);
  return id;
}

static int op_calloc(size_t nmemb, size_t elem_size) {
  int id = next_base_id++;
  size_t total = nmemb * elem_size;
  if (id >= MAX_OBJS || total > MAX_OBJ_SIZE) {
    die("op_calloc overflow");
  }
  unsigned char *p = (unsigned char *)calloc(nmemb, elem_size);
  if (total > 0 && p == NULL) {
    die("calloc returned NULL");
  }
  objs[id].live = 1;
  objs[id].kind = 'C';
  objs[id].size = total;
  objs[id].ptr = p;
  memset(objs[id].init, 0, MAX_OBJ_SIZE);
  if (total > 0) {
    memset(objs[id].init, 1, total);
  }
  printf("B %d %lu C\n", id, (unsigned long)total);
  return id;
}

static int op_realloc(int old_base, size_t new_size) {
  int id = next_base_id++;
  if (id >= MAX_OBJS || new_size == 0 || new_size > MAX_OBJ_SIZE) {
    die("op_realloc overflow");
  }
  if (old_base == 0) {
    unsigned char *p = (unsigned char *)realloc(NULL, new_size);
    if (p == NULL) {
      die("realloc(NULL, n) returned NULL");
    }
    objs[id].live = 1;
    objs[id].kind = 'H';
    objs[id].size = new_size;
    objs[id].ptr = p;
    memset(objs[id].init, 0, MAX_OBJ_SIZE);
    printf("RL %d 0 %lu\n", id, (unsigned long)new_size);
    return id;
  }
  Obj *old = get_obj(old_base);
  if (old->kind != 'H' && old->kind != 'C') {
    die("realloc on non-heap base");
  }
  size_t copy_n = old->size < new_size ? old->size : new_size;
  unsigned char saved_init[MAX_OBJ_SIZE];
  memset(saved_init, 0, sizeof(saved_init));
  if (copy_n > 0) {
    memcpy(saved_init, old->init, copy_n);
  }
  unsigned char *p = (unsigned char *)realloc(old->ptr, new_size);
  if (p == NULL) {
    die("realloc returned NULL");
  }
  old->ptr = NULL;
  old->live = 0;
  objs[id].live = 1;
  objs[id].kind = 'H';
  objs[id].size = new_size;
  objs[id].ptr = p;
  memset(objs[id].init, 0, MAX_OBJ_SIZE);
  if (copy_n > 0) {
    memcpy(objs[id].init, saved_init, copy_n);
  }
  printf("RL %d %d %lu\n", id, old_base, (unsigned long)new_size);
  return id;
}

static void op_write_byte(int base, size_t off, unsigned char val) {
  Obj *o = get_obj(base);
  if (off >= o->size) {
    die("write_byte OOB");
  }
  o->ptr[off] = val;
  o->init[off] = 1;
  printf("WB %d %lu %u\n", base, (unsigned long)off, (unsigned)val);
}

static void op_write_wchar(int base, size_t byte_off, wchar_t val) {
  Obj *o = get_obj(base);
  size_t wsz = sizeof(wchar_t);
  if (byte_off % wsz != 0 || byte_off + wsz > o->size) {
    die("write_wchar OOB/unaligned");
  }
  memcpy(o->ptr + byte_off, &val, wsz);
  memset(o->init + byte_off, 1, wsz);
  printf("WW %d %lu %ld\n", base, (unsigned long)byte_off, (long)val);
}

static void op_memset(int base, size_t off, int c, size_t n) {
  Obj *o = get_obj(base);
  if (off > o->size || n > o->size - off) {
    die("memset OOB");
  }
  if (o->size == 0 || o->ptr == NULL) {
    die("memset on empty/NULL base");
  }
  void *ret = memset(o->ptr + off, c, n);
  if (ret != (void *)(o->ptr + off)) {
    die("memset return pointer mismatch");
  }
  if (n > 0) {
    memset(o->init + off, 1, n);
  }
  printf("MS %d %lu %d %lu\n", base, (unsigned long)off, c, (unsigned long)n);
}

static void op_memcpy(int dbase, size_t doff, int sbase, size_t soff, size_t n) {
  Obj *d = get_obj(dbase);
  Obj *s = get_obj(sbase);
  if (doff > d->size || n > d->size - doff || soff > s->size || n > s->size - soff) {
    die("memcpy OOB");
  }
  if (dbase == sbase && n > 0 && doff < soff + n && soff < doff + n) {
    die("memcpy overlap");
  }
  if (d->ptr == NULL || s->ptr == NULL) {
    die("memcpy NULL");
  }
  void *ret = memcpy(d->ptr + doff, s->ptr + soff, n);
  if (ret != (void *)(d->ptr + doff)) {
    die("memcpy return pointer mismatch");
  }
  if (n > 0) {
    memcpy(d->init + doff, s->init + soff, n);
  }
  printf("MC %d %lu %d %lu %lu\n",
         dbase, (unsigned long)doff, sbase, (unsigned long)soff, (unsigned long)n);
}

static void op_memmove(int dbase, size_t doff, int sbase, size_t soff, size_t n) {
  Obj *d = get_obj(dbase);
  Obj *s = get_obj(sbase);
  if (doff > d->size || n > d->size - doff || soff > s->size || n > s->size - soff) {
    die("memmove OOB");
  }
  if (d->ptr == NULL || s->ptr == NULL) {
    die("memmove NULL");
  }
  void *ret = memmove(d->ptr + doff, s->ptr + soff, n);
  if (ret != (void *)(d->ptr + doff)) {
    die("memmove return pointer mismatch");
  }
  if (n > 0) {
    memmove(d->init + doff, s->init + soff, n);
  }
  printf("MM %d %lu %d %lu %lu\n",
         dbase, (unsigned long)doff, sbase, (unsigned long)soff, (unsigned long)n);
}

static void op_read_byte(int base, size_t off) {
  Obj *o = get_obj(base);
  if (off >= o->size) {
    die("read_byte OOB");
  }
  if (!o->init[off]) {
    printf("R %d %lu U\n", base, (unsigned long)off);
  } else {
    printf("R %d %lu %u\n", base, (unsigned long)off, (unsigned)o->ptr[off]);
  }
}

static void op_read_all(int base) {
  Obj *o = get_obj(base);
  size_t i;
  for (i = 0; i < o->size; i++) {
    op_read_byte(base, i);
  }
}

static void check_initialized_prefix_until_nul(const Obj *o, size_t off) {
  size_t i = off;
  while (i < o->size) {
    if (!o->init[i]) {
      die("string op reads uninitialized byte");
    }
    if (o->ptr[i] == 0) {
      return;
    }
    i++;
  }
  die("string op missing NUL terminator");
}

static void op_strlen(int base, size_t off) {
  Obj *o = get_obj(base);
  if (off >= o->size) {
    die("strlen OOB");
  }
  check_initialized_prefix_until_nul(o, off);
  size_t len = strlen((const char *)(o->ptr + off));
  printf("SL %d %lu %lu\n", base, (unsigned long)off, (unsigned long)len);
}

static void op_strnlen(int base, size_t off, size_t limit) {
  Obj *o = get_obj(base);
  size_t i;
  if (off > o->size) {
    die("strnlen OOB");
  }
  for (i = 0; i < limit; i++) {
    if (off + i >= o->size || !o->init[off + i]) {
      die("strnlen reads OOB/uninit");
    }
    if (o->ptr[off + i] == 0) {
      break;
    }
  }
  size_t len = c99_strnlen((const char *)(o->ptr + off), limit);
  printf("SNL %d %lu %lu %lu\n",
         base, (unsigned long)off, (unsigned long)limit, (unsigned long)len);
}

static void op_strchr(int base, size_t off, int c) {
  Obj *o = get_obj(base);
  if (off >= o->size) {
    die("strchr OOB");
  }
  check_initialized_prefix_until_nul(o, off);
  const char *p = strchr((const char *)(o->ptr + off), c);
  long found = (p == NULL) ? -1L : (long)(p - (const char *)o->ptr);
  printf("SC %d %lu %d %ld\n", base, (unsigned long)off, c, found);
}

static void op_memchr(int base, size_t off, int c, size_t n) {
  Obj *o = get_obj(base);
  size_t i;
  if (off > o->size || n > o->size - off) {
    die("memchr OOB");
  }
  for (i = 0; i < n; i++) {
    if (!o->init[off + i]) {
      die("memchr reads uninitialized byte");
    }
  }
  const void *p = memchr(o->ptr + off, c, n);
  long found = (p == NULL) ? -1L : (long)((const unsigned char *)p - o->ptr);
  printf("MCH %d %lu %d %lu %ld\n",
         base, (unsigned long)off, c, (unsigned long)n, found);
}

static void check_initialized_wstring(const Obj *o, size_t byte_off) {
  size_t wsz = sizeof(wchar_t);
  size_t pos = byte_off;
  if (byte_off % wsz != 0 || byte_off >= o->size) {
    die("wstring OOB/unaligned");
  }
  while (pos + wsz <= o->size) {
    size_t k;
    wchar_t w;
    for (k = 0; k < wsz; k++) {
      if (!o->init[pos + k]) {
        die("wstring reads uninitialized byte");
      }
    }
    memcpy(&w, o->ptr + pos, wsz);
    if (w == L'\0') {
      return;
    }
    pos += wsz;
  }
  die("wstring missing L'\\0' terminator");
}

static void op_wcslen(int base, size_t byte_off) {
  Obj *o = get_obj(base);
  check_initialized_wstring(o, byte_off);
  size_t len = wcslen((const wchar_t *)(const void *)(o->ptr + byte_off));
  printf("WL %d %lu %lu\n", base, (unsigned long)byte_off, (unsigned long)len);
}

static void op_wcschr(int base, size_t byte_off, wchar_t wc) {
  Obj *o = get_obj(base);
  check_initialized_wstring(o, byte_off);
  const wchar_t *p = wcschr((const wchar_t *)(const void *)(o->ptr + byte_off), wc);
  long found = (p == NULL) ? -1L : (long)((const unsigned char *)p - o->ptr);
  printf("WC %d %lu %ld %ld\n", base, (unsigned long)byte_off, (long)wc, found);
}

static void op_wmemchr(int base, size_t byte_off, wchar_t wc, size_t nw) {
  Obj *o = get_obj(base);
  size_t wsz = sizeof(wchar_t);
  size_t total = nw * wsz;
  size_t i;
  if (byte_off % wsz != 0 || byte_off > o->size || total > o->size - byte_off) {
    die("wmemchr OOB/unaligned");
  }
  for (i = 0; i < total; i++) {
    if (!o->init[byte_off + i]) {
      die("wmemchr reads uninitialized byte");
    }
  }
  const wchar_t *p = wmemchr((const wchar_t *)(const void *)(o->ptr + byte_off), wc, nw);
  long found = (p == NULL) ? -1L : (long)((const unsigned char *)p - o->ptr);
  printf("WM %d %lu %ld %lu %ld\n",
         base, (unsigned long)byte_off, (long)wc, (unsigned long)nw, found);
}

/* ------------------------------------------------------------------------
 * Deterministic edge-case scenarios
 * ------------------------------------------------------------------------ */

static void run_memset_edges(void) {
  static const int vals[] = {
    0, 1, 0x42, 0x7f, 0x80, 0xff, -1, -128, -129, 256, 0x1ff, 0x12345678, -0x12345678
  };
  size_t i;
  unsigned char lbuf[16];

  scen_begin("memset_edges");
  int g = decl_global(16);
  int l = decl_local(lbuf, 16);

  /* n == 0 on valid offset and one-past-end */
  op_memset(g, 0, 0x55, 0);
  op_memset(g, 16, 0x55, 0);
  op_read_all(g);

  for (i = 0; i < sizeof(vals) / sizeof(vals[0]); i++) {
    op_memset(l, 2, vals[i], 6);
    op_read_byte(l, 0);
    op_read_byte(l, 2);
    op_read_byte(l, 7);
    op_read_byte(l, 8);
  }
  op_memset(l, 0, 0, 16);
  op_memset(l, 4, 0xab, 1);
  op_read_all(l);
  scen_end();
}

static void run_memcpy_cross(void) {
  unsigned char l1[16];
  unsigned char l2[16];
  size_t i;

  scen_begin("memcpy_cross");
  int g = decl_global(16);
  int a = decl_local(l1, 16);
  int b = decl_local(l2, 16);
  int h = op_malloc(16);

  for (i = 0; i < 8; i++) {
    op_write_byte(a, i, (unsigned char)(10 + i));
  }
  /* Copy initialized slice a[0..7] -> g[4..11] */
  op_memcpy(g, 4, a, 0, 8);
  op_read_all(g);
  /* Copy slice including uninitialized bytes a[4..11] -> b[0..7] */
  op_memcpy(b, 0, a, 4, 8);
  op_read_all(b);
  /* Copy to heap + n == 0 at end */
  op_memcpy(h, 0, g, 0, 16);
  op_memcpy(h, 16, g, 16, 0);
  op_memcpy(h, 2, h, 10, 4); /* disjoint intra-object */
  op_read_all(h);
  scen_end();
}

static void run_memmove_overlap(void) {
  unsigned char lbuf[16];
  size_t i;

  scen_begin("memmove_overlap");
  int b = decl_local(lbuf, 16);
  for (i = 0; i < 16; i++) {
    op_write_byte(b, i, (unsigned char)(1 + i));
  }
  /* Forward overlap: dst > src */
  op_memmove(b, 3, b, 0, 8);
  op_read_all(b);
  /* Backward overlap: dst < src */
  op_memmove(b, 1, b, 4, 10);
  op_read_all(b);
  /* Identical src == dst */
  op_memmove(b, 2, b, 2, 6);
  op_read_all(b);
  /* n == 0 overlap */
  op_memmove(b, 0, b, 0, 0);
  op_memmove(b, 16, b, 16, 0);
  op_read_all(b);
  scen_end();
}

static void run_strlen_strnlen_edges(void) {
  unsigned char lbuf[24];
  size_t i;

  /* Periodic 4-byte pattern matching BMEM-03 (#51): [0, 3, 2, 1, 0, 3, 2, 1, ...] */
  scen_begin("strlen_strnlen_periodic");
  int b = decl_local(lbuf, 20);
  for (i = 0; i < 20; i++) {
    unsigned char v = (i % 4 == 0) ? 0u : (unsigned char)(4u - (i % 4));
    op_write_byte(b, i, v);
  }
  for (i = 0; i <= 16; i++) {
    op_strlen(b, i);
    op_strnlen(b, i, 0);
    op_strnlen(b, i, 2);
    op_strnlen(b, i, 4);
    op_strnlen(b, i, 1000);
    op_strchr(b, i, 0);
    op_memchr(b, i, 0, 4);
  }
  scen_end();

  /* Empty string, interior NULs, long limit */
  scen_begin("strlen_strnlen_basic");
  int g = decl_global(12);
  op_strlen(g, 0);
  op_strnlen(g, 0, 0);
  op_strnlen(g, 0, 1000);
  op_write_byte(g, 0, 'a');
  op_write_byte(g, 1, 'b');
  op_write_byte(g, 2, 'c');
  op_write_byte(g, 3, 0);
  op_write_byte(g, 4, 'd');
  op_write_byte(g, 5, 'e');
  op_write_byte(g, 6, 0);
  op_strlen(g, 0);
  op_strlen(g, 1);
  op_strlen(g, 3);
  op_strlen(g, 4);
  op_strnlen(g, 0, 0);
  op_strnlen(g, 0, 2);
  op_strnlen(g, 0, 3);
  op_strnlen(g, 0, 1000);
  scen_end();
}

static void run_strchr_memchr_edges(void) {
  unsigned char lbuf[16];

  scen_begin("strchr_memchr_edges");
  int b = decl_local(lbuf, 10);
  /* "ab\0ca\xff\x80d\0\0" */
  op_write_byte(b, 0, 'a');
  op_write_byte(b, 1, 'b');
  op_write_byte(b, 2, 0);
  op_write_byte(b, 3, 'c');
  op_write_byte(b, 4, 'a');
  op_write_byte(b, 5, 0xff);
  op_write_byte(b, 6, 0x80);
  op_write_byte(b, 7, 'd');
  op_write_byte(b, 8, 0);
  op_write_byte(b, 9, 0);

  /* strchr stops at NUL at index 2, so 'c' and 'd' are not found from 0 */
  op_strchr(b, 0, 'a');
  op_strchr(b, 0, 'b');
  op_strchr(b, 0, 0);
  op_strchr(b, 0, 'c');
  op_strchr(b, 0, 'z');
  /* Truncation of c argument: 0x100 + 'b' == 'b', 0x100 == 0 */
  op_strchr(b, 0, 0x100 + 'b');
  op_strchr(b, 0, 0x100);
  /* Starting at index 3: contains 0xff (-1) and 0x80 (-128) */
  op_strchr(b, 3, -1);
  op_strchr(b, 3, 0xff);
  op_strchr(b, 3, 0x1ff);
  op_strchr(b, 3, -128);
  op_strchr(b, 3, 0x80);
  op_strchr(b, 3, 0);

  /* memchr searches past NUL at index 2! */
  op_memchr(b, 0, 'c', 10);
  op_memchr(b, 0, 'c', 3);
  op_memchr(b, 0, 'a', 0);
  op_memchr(b, 0, 0, 0);
  op_memchr(b, 0, 0, 10);
  op_memchr(b, 0, -1, 10);
  op_memchr(b, 0, 0x1ff, 10);
  op_memchr(b, 0, -128, 10);
  op_memchr(b, 0, 'd', 8);
  op_memchr(b, 0, 'd', 7);
  scen_end();
}

static void run_wchar_edges(void) {
  wchar_t wbuf[12];
  size_t wsz = sizeof(wchar_t);
  size_t i;

  scen_begin("wchar_edges");
  int b = decl_local((unsigned char *)(void *)wbuf, sizeof(wbuf));
  /* [L'A', L'B', L'\0', L'C', 0x1234, L'\0', 0, 1, 0, 1, 0, 0] */
  op_write_wchar(b, 0 * wsz, (wchar_t)'A');
  op_write_wchar(b, 1 * wsz, (wchar_t)'B');
  op_write_wchar(b, 2 * wsz, L'\0');
  op_write_wchar(b, 3 * wsz, (wchar_t)'C');
  op_write_wchar(b, 4 * wsz, (wchar_t)0x1234);
  op_write_wchar(b, 5 * wsz, L'\0');
  for (i = 6; i < 12; i++) {
    op_write_wchar(b, i * wsz, (i % 2 == 0) ? L'\0' : (wchar_t)1);
  }

  op_wcslen(b, 0 * wsz);
  op_wcslen(b, 1 * wsz);
  op_wcslen(b, 2 * wsz);
  op_wcslen(b, 3 * wsz);
  op_wcslen(b, 7 * wsz);

  op_wcschr(b, 0 * wsz, (wchar_t)'A');
  op_wcschr(b, 0 * wsz, (wchar_t)'B');
  op_wcschr(b, 0 * wsz, L'\0');
  op_wcschr(b, 0 * wsz, (wchar_t)'C'); /* after NUL -> NULL */
  op_wcschr(b, 3 * wsz, (wchar_t)0x1234);
  op_wcschr(b, 3 * wsz, L'\0');

  op_wmemchr(b, 0 * wsz, (wchar_t)'C', 6); /* searches past L'\0' */
  op_wmemchr(b, 0 * wsz, (wchar_t)'C', 3);
  op_wmemchr(b, 0 * wsz, (wchar_t)'A', 0);
  op_wmemchr(b, 0 * wsz, (wchar_t)0x1234, 6);
  op_wmemchr(b, 6 * wsz, L'\0', 6);
  scen_end();
}

static void run_malloc_calloc_realloc_edges(void) {
  size_t i;

  scen_begin("malloc_calloc_free_edges");
  op_free(0); /* free(NULL) */
  int z0 = op_malloc(0);
  op_free(z0);
  int c0a = op_calloc(0, 8);
  op_free(c0a);
  int c0b = op_calloc(8, 0);
  op_free(c0b);

  int c1 = op_calloc(4, 4);
  op_read_all(c1);
  op_write_byte(c1, 5, 0x77);
  op_read_byte(c1, 5);
  op_read_byte(c1, 6);

  int m1 = op_malloc(8);
  op_read_byte(m1, 0); /* U */
  op_memset(m1, 0, 0x33, 8);
  op_read_all(m1);
  op_free(m1);
  op_free(c1);
  scen_end();

  scen_begin("realloc_lifecycle");
  /* realloc(NULL, 8) */
  int r1 = op_realloc(0, 8);
  op_read_byte(r1, 0); /* U */
  for (i = 0; i < 8; i++) {
    op_write_byte(r1, i, (unsigned char)(0x20 + i));
  }
  /* Grow 8 -> 16: first 8 bytes preserved, bytes 8..15 uninitialized */
  int r2 = op_realloc(r1, 16);
  op_read_all(r2);
  for (i = 8; i < 16; i++) {
    op_write_byte(r2, i, (unsigned char)(0x40 + i));
  }
  /* Shrink 16 -> 5: first 5 bytes preserved */
  int r3 = op_realloc(r2, 5);
  op_read_all(r3);
  /* Same size 5 -> 5 */
  int r4 = op_realloc(r3, 5);
  op_read_all(r4);
  op_free(r4);

  /* realloc(malloc(0), 12) -> valid 12-byte uninitialized block */
  int mz = op_malloc(0);
  int rz = op_realloc(mz, 12);
  op_read_byte(rz, 0); /* U */
  op_memset(rz, 0, 0x99, 12);
  op_read_all(rz);
  op_free(rz);
  scen_end();
}

/* ------------------------------------------------------------------------
 * Randomized differential scenarios
 * ------------------------------------------------------------------------ */

static void run_rand_mem_ops(int count) {
  int k;
  unsigned char l1[32];
  unsigned char l2[32];

  for (k = 0; k < count; k++) {
    scen_begin("rand_mem_ops");
    size_t sz1 = 4 + rnd_below(29);
    size_t sz2 = 4 + rnd_below(29);
    int b1 = decl_local(l1, sz1);
    int b2 = decl_local(l2, sz2);
    int ops = 4 + (int)rnd_below(6);
    int step;
    for (step = 0; step < ops; step++) {
      int kind = (int)rnd_below(4);
      if (kind == 0) {
        int dst = rnd_below(2) ? b1 : b2;
        size_t dsz = (dst == b1) ? sz1 : sz2;
        size_t off = rnd_below(dsz + 1);
        size_t n = rnd_below(dsz - off + 1);
        int c = (int)(rnd64() % 1024u) - 512;
        op_memset(dst, off, c, n);
      } else if (kind == 1) {
        int dst = rnd_below(2) ? b1 : b2;
        int src = (dst == b1) ? b2 : b1;
        size_t dsz = (dst == b1) ? sz1 : sz2;
        size_t ssz = (src == b1) ? sz1 : sz2;
        size_t doff = rnd_below(dsz + 1);
        size_t soff = rnd_below(ssz + 1);
        size_t maxn = (dsz - doff < ssz - soff) ? (dsz - doff) : (ssz - soff);
        size_t n = rnd_below(maxn + 1);
        op_memcpy(dst, doff, src, soff, n);
      } else if (kind == 2) {
        int b = rnd_below(2) ? b1 : b2;
        size_t sz = (b == b1) ? sz1 : sz2;
        size_t doff = rnd_below(sz + 1);
        size_t soff = rnd_below(sz + 1);
        size_t maxn = (sz - doff < sz - soff) ? (sz - doff) : (sz - soff);
        size_t n = rnd_below(maxn + 1);
        op_memmove(b, doff, b, soff, n);
      } else {
        int b = rnd_below(2) ? b1 : b2;
        size_t sz = (b == b1) ? sz1 : sz2;
        size_t off = rnd_below(sz);
        unsigned char val = rnd_byte();
        op_write_byte(b, off, val);
      }
    }
    op_read_all(b1);
    op_read_all(b2);
    scen_end();
  }
}

static void run_rand_str_ops(int count) {
  int k;
  unsigned char lbuf[32];

  for (k = 0; k < count; k++) {
    scen_begin("rand_str_ops");
    size_t sz = 4 + rnd_below(25);
    int b = decl_local(lbuf, sz);
    size_t i;
    for (i = 0; i < sz - 1; i++) {
      unsigned char v = (rnd_below(5) == 0) ? 0u : (unsigned char)(1u + rnd_below(255));
      op_write_byte(b, i, v);
    }
    op_write_byte(b, sz - 1, 0u);

    int q;
    for (q = 0; q < 4; q++) {
      size_t off = rnd_below(sz);
      size_t lim = rnd_below(sz + 6);
      int c = (int)(rnd64() % 600u) - 200;
      size_t mn = rnd_below(sz - off + 1);
      op_strlen(b, off);
      op_strnlen(b, off, lim);
      op_strchr(b, off, c);
      op_memchr(b, off, c, mn);
    }
    scen_end();
  }
}

static void run_rand_wchar_ops(int count) {
  int k;
  wchar_t wbuf[16];
  size_t wsz = sizeof(wchar_t);

  for (k = 0; k < count; k++) {
    scen_begin("rand_wchar_ops");
    size_t nw = 3 + rnd_below(12);
    int b = decl_local((unsigned char *)(void *)wbuf, nw * wsz);
    size_t i;
    for (i = 0; i < nw - 1; i++) {
      wchar_t v = (rnd_below(4) == 0) ? L'\0' : (wchar_t)(1 + rnd_below(16));
      op_write_wchar(b, i * wsz, v);
    }
    op_write_wchar(b, (nw - 1) * wsz, L'\0');

    int q;
    for (q = 0; q < 3; q++) {
      size_t idx = rnd_below(nw);
      wchar_t target = (rnd_below(4) == 0) ? L'\0' : (wchar_t)(1 + rnd_below(18));
      size_t lim = rnd_below(nw - idx + 1);
      op_wcslen(b, idx * wsz);
      op_wcschr(b, idx * wsz, target);
      op_wmemchr(b, idx * wsz, target, lim);
    }
    scen_end();
  }
}

static void run_rand_heap_ops(int count) {
  int k;
  for (k = 0; k < count; k++) {
    scen_begin("rand_heap_ops");
    int cur = 0;
    size_t cur_sz = 0;
    if (rnd_below(2) == 0) {
      cur_sz = 4 + rnd_below(20);
      cur = op_malloc(cur_sz);
      op_memset(cur, 0, (int)rnd_byte(), cur_sz);
    } else {
      size_t nm = 1 + rnd_below(8);
      size_t es = 1 + rnd_below(4);
      cur_sz = nm * es;
      cur = op_calloc(nm, es);
    }
    int steps = 2 + (int)rnd_below(4);
    int s;
    for (s = 0; s < steps; s++) {
      size_t nsz = 1 + rnd_below(28);
      cur = op_realloc(cur, nsz);
      cur_sz = nsz;
      op_read_all(cur);
      size_t off = rnd_below(cur_sz);
      op_write_byte(cur, off, rnd_byte());
    }
    op_read_all(cur);
    op_free(cur);
    scen_end();
  }
}

int main(void) {
  int wchar_signed = ((wchar_t)(-1) < (wchar_t)0) ? 1 : 0;
  printf("H_WCHAR %lu %d\n", (unsigned long)sizeof(wchar_t), wchar_signed);

  run_memset_edges();
  run_memcpy_cross();
  run_memmove_overlap();
  run_strlen_strnlen_edges();
  run_strchr_memchr_edges();
  run_wchar_edges();
  run_malloc_calloc_realloc_edges();

  run_rand_mem_ops(100);
  run_rand_str_ops(100);
  run_rand_wchar_ops(50);
  run_rand_heap_ops(60);

  return 0;
}
