// DEFECT: bug_precision_then_override
// ROLE: bug
// ISSUE: 216
// C99: defined (option handling defect, no UB involved)
// OBSERVED: after -eva-precision 1 set -eva-slevel to 10 in a first run, the user's explicit -eva-slevel 10 in the -then run is overridden by -eva-precision 3 (set to 35); likewise -eva-domains cvalue after -eva-precision 0 is overridden (equality enabled)
// SOUND: an option set explicitly by the user is never overridden by -eva-precision (already set ... not modified)
// RUN: slevel | -eva -eva-no-show-progress -eva-precision 1 -then -eva-slevel 10 -eva-precision 3 -eva
// RUN: domains | -eva -eva-no-show-progress -eva-precision 0 -then -eva-domains cvalue -eva-precision 3 -eva
// EXPECT: slevel present option -eva-slevel set to 10\..*option -eva-slevel set to 35\.
// EXPECT: slevel absent option -eva-slevel already set to 10
// EXPECT: domains present option -eva-domains set to 'cvalue' \(default value\)\..*option -eva-domains set to 'cvalue,equality,gauges,symbolic-locations'\.
// EXPECT: domains absent option -eva-domains already set
/* #216: -eva-precision overrides an explicit option set in a -then run. */
volatile int nd;
int main(void) {
  int c = 0;
  for (int i = 0; i < 3; i++)
    if (nd) c++;
  return c;
}
