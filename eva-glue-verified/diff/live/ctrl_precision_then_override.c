// DEFECT: bug_precision_then_override
// ROLE: ctrl
// ISSUE: 216
// C99: defined
// OBSERVED: single run, or a user value different from the previous precision value: the explicit option is kept
// RUN: slevel_single | -eva -eva-no-show-progress -eva-slevel 10 -eva-precision 3
// RUN: slevel_other | -eva -eva-no-show-progress -eva-precision 1 -then -eva-slevel 12 -eva-precision 3 -eva
// RUN: domains_single | -eva -eva-no-show-progress -eva-domains cvalue -eva-precision 3
// EXPECT: slevel_single present option -eva-slevel already set to 10 \(not modified\)
// EXPECT: slevel_other present option -eva-slevel already set to 12 \(not modified\)
// EXPECT: domains_single present option -eva-domains already set to '@default,cvalue' \(not modified\)
/* control for #216 */
volatile int nd;
int main(void) {
  int c = 0;
  for (int i = 0; i < 3; i++)
    if (nd) c++;
  return c;
}
