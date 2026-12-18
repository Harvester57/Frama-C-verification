/* Positive Tier B regression check: exercises indirect function-pointer calls
   (including function-designator decay and explicit dereference), struct
   pass-by-value, struct return-by-value (-fstruct-passing), and structured
   forward goto/label cleanup. Must certify end-to-end through fc-certc
   and execute with exit code 0. */
#include <stdint.h>

struct Pair {
  int32_t x;
  int32_t y;
};

typedef int32_t (*pair_op_t)(struct Pair);

static struct Pair make_pair(int32_t a, int32_t b) {
  struct Pair p;
  p.x = a;
  p.y = b;
  return p;
}

static int32_t sum_pair(struct Pair p) {
  return p.x + p.y;
}

static int32_t diff_pair(struct Pair p) {
  return p.x - p.y;
}

static int32_t apply_pair_op(pair_op_t fn, struct Pair p) {
  int32_t out = 0;
  if (p.x < 0) {
    out = -1;
    goto done;
  }
  out = fn(p);
done:
  return out;
}

int main(void) {
  struct Pair p = make_pair(30, 12);
  struct Pair neg = make_pair(-1, 5);
  pair_op_t op = sum_pair;
  int32_t s = apply_pair_op(op, p);
  int32_t n = apply_pair_op(op, neg);
  pair_op_t op2 = &diff_pair;
  int32_t d = (*op2)(p);
  if (s != 42 || d != 18 || n != -1) {
    return 1;
  }
  return 0;
}
