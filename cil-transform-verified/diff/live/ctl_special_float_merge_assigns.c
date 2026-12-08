/* ctl_special_float_merge_assigns (#249 control): the same source with
   -warn-special-float none; WP does not prove the assigns \nothing. */
int g;
/*@ assigns \nothing;
    behavior nan: assumes x < 0; ensures \is_NaN(\result);
    behavior ok: assumes x >= 0; assigns g; ensures \result == x;
    complete behaviors nan, ok; disjoint behaviors nan, ok; */
double f(double x) { g = 1; return x; }
int main(void) { return 0; }
