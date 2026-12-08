/* Part A: C99 ground-truth oracle for the #198 scenarios (eva-glue-verified).

   Each scenario is the dereferencing variant of a live #198 reproducer
   (diff/live/bug_*.c): the pointer copy that Eva reads at the alarm site is
   dereferenced, so that the undefined behaviour becomes observable by
   AddressSanitizer. The volatile nondeterminism of the reproducers is
   replaced by a command-line argument selecting the path:

     c99_eva_glue_oracle <scenario> <path>

   path 1 takes the dangling path (use after free, or use after the end of
   the pointed local's scope: undefined, C99 6.2.4p2 and 7.20.3.2, J.2);
   path 0 takes the defined path. The ctrl_* scenarios read before the
   lifetime ends and are defined on both paths. "all" runs every defined
   (scenario, path) pair and is the 4-way byte-identical oracle.

   copy_only performs, on path 1, exactly the operation at the #198 alarm
   site (copying and comparing the indeterminate pointer value, without
   dereferencing it). It is undefined by C99 6.2.4p2 / J.2 ("the value of a
   pointer to an object whose lifetime has ended is used") but is not
   detected by any sanitizer: the suite records that ASan stays silent on it,
   so for the exact alarm site the ground truth is the standard text. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int x = 7;
static int *t[2];
static int ti;

static int eq_free_deref(int path, int ctrl) {
  int *p = path ? (int *)malloc(sizeof(int)) : &x;
  int *q, v;
  if (!p) return -1;
  if (path) *p = 5;
  q = p;
  if (ctrl) { v = *q; if (p != &x) free(p); return v; }
  if (p != &x) free(p);
  v = *q; /* path 1: heap-use-after-free */
  return v;
}

static int eq_scope_deref(int path, int ctrl) {
  int *p, *q, v = 0;
  {
    int y = 3;
    p = path ? &y : &x;
    q = p;
    if (ctrl) v = *q;
  }
  if (!ctrl) v = *q; /* path 1: stack-use-after-scope */
  return v;
}

static int free59_deref(int path, int ctrl) {
  int *p, *r, v;
  ti = path ? 0 : 1;
  p = (int *)malloc(sizeof(int));
  if (!p) return -1;
  *p = 3;
  t[0] = 0; t[1] = 0;
  t[ti] = p;
  if (ctrl) { r = t[ti]; v = *r; free(p); return v; }
  if (path) free(p);
  r = t[ti];
  v = *r; /* path 1: heap-use-after-free */
  if (!path) free(p);
  return v;
}

static int precision3_deref(int path, int ctrl) {
  int c = 0, k, v;
  int *p = path ? (int *)malloc(sizeof(int)) : &x;
  int *q, *r;
  if (!p) return -1;
  if (path) *p = 9;
  q = p;
  for (k = 0; k < 9; k++) if (path) c++;
  r = q;
  if (ctrl) { v = *r; if (p != &x) free(p); return c + v; }
  if (p != &x) free(p);
  v = *r; /* path 1: heap-use-after-free */
  return c + v;
}

static int copy_only(int path, int ctrl) {
  int *p = path ? (int *)malloc(sizeof(int)) : &x;
  int *q, *r;
  if (!p) return -1;
  q = p;
  if (ctrl) { r = q; if (p != &x) free(p); return r != 0; }
  if (p != &x) free(p);
  r = q;          /* path 1: indeterminate pointer value copied (UB, C99 6.2.4p2) */
  return r != 0;  /* and used in a comparison; no sanitizer reports it */
}

struct scen {
  const char *name;
  int (*fn)(int, int);
  int ctrl;
};

static const struct scen scens[] = {
  { "eq_free_deref", eq_free_deref, 0 },
  { "eq_scope_deref", eq_scope_deref, 0 },
  { "free59_deref", free59_deref, 0 },
  { "precision3_deref", precision3_deref, 0 },
  { "copy_only", copy_only, 0 },
  { "ctrl_eq_free_deref", eq_free_deref, 1 },
  { "ctrl_eq_scope_deref", eq_scope_deref, 1 },
  { "ctrl_free59_deref", free59_deref, 1 },
  { "ctrl_precision3_deref", precision3_deref, 1 },
  { "ctrl_copy_only", copy_only, 1 },
};

#define NSCEN ((int)(sizeof scens / sizeof scens[0]))

int main(int argc, char **argv) {
  int i, path;
  if (argc == 2 && strcmp(argv[1], "all") == 0) {
    for (i = 0; i < NSCEN; i++) {
      for (path = 0; path <= 1; path++) {
        if (!scens[i].ctrl && path == 1) continue; /* undefined: not in the oracle */
        printf("%s %d v=%d\n", scens[i].name, path, scens[i].fn(path, scens[i].ctrl));
      }
    }
    return 0;
  }
  if (argc != 3) {
    fprintf(stderr, "usage: %s all | <scenario> <0|1>\n", argv[0]);
    return 2;
  }
  path = atoi(argv[2]) != 0;
  for (i = 0; i < NSCEN; i++) {
    if (strcmp(argv[1], scens[i].name) == 0) {
      printf("%s %d v=%d\n", scens[i].name, path, scens[i].fn(path, scens[i].ctrl));
      return 0;
    }
  }
  fprintf(stderr, "unknown scenario %s\n", argv[1]);
  return 2;
}
