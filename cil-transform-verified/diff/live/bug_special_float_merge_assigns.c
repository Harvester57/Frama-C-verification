/* bug_special_float_merge_assigns (#249): contract_special_float replaces
   the default assigns \nothing by the assigns g of the remaining behavior,
   so WP proves f although f writes g for x >= 0 under default assigns \nothing. */
int g;
/*@ assigns \nothing;
    behavior nan: assumes x < 0; ensures \is_NaN(\result);
    behavior ok: assumes x >= 0; assigns g; ensures \result == x;
    complete behaviors nan, ok; disjoint behaviors nan, ok; */
double f(double x) { g = 1; return x; }
int main(void) { return 0; }
