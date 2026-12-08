// DEFECT: bug_shift_trivial_zoverflow_crash
// ROLE: bug
// FRAMAC:
// UB: na
// EXPECT: crash Unexpected error \(Z.Overflow\)
// OBSERVED: same crash for an int left operand and a count of 2^62
int k(void) { return 1 << 4611686018427387904LL; }
