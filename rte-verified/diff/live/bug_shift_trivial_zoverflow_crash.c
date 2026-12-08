// DEFECT: bug_shift_trivial_zoverflow_crash
// ROLE: bug
// FRAMAC:
// UB: na
// EXPECT: crash Unexpected error \(Z.Overflow\)
// OBSERVED: Fclib Z.shift_left_z raises Z.Overflow inside Rte.shift_overflow_assertion
long long h(void) { return 1LL << 0x7fffffffffffffffLL; }
