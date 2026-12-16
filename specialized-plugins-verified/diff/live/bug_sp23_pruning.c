int leaf(void) { return 1; }
int dead_leaf(void) { return 2; }
int aaa_callee(void) { return 3; }
int zzz_caller(void) { return aaa_callee(); }
int cyc2(void);
int cyc1(void) { return cyc2(); }
int cyc2(void) { return cyc1(); }
int main(void) { return leaf(); }
