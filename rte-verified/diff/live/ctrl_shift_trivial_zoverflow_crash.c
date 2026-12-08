// DEFECT: bug_shift_trivial_zoverflow_crash
// ROLE: ctrl
// FRAMAC:
// UB: na
// EXPECT: present guaranteed RTE: assert shift: 0 <= 64 < 32
// OBSERVED: a large count below 2^62 is reported as an invalid shift without crashing
int k(void) { return 1 << 64; }
