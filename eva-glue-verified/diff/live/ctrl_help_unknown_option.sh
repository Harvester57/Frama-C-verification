#!/usr/bin/env bash
# DEFECT: bug_help_unknown_option
# ROLE: ctrl
# ISSUE: 218
# C99: not applicable (help text)
# OBSERVED: the option the help should name, -eva-equality-through-calls, is registered and accepted
# RUN: help | sh
# EXPECT: help present -eva-equality-through-calls <none\|formals\|all> Propagate equalities through
# EXPECT: help present REGISTERED_OPTION_RC=0
# EXPECT: help absent is unknown
# control for #218: the renamed option exists.
frama-c -eva-help-options 2>&1 | grep -A1 -e '^-eva-equality-through-calls '
frama-c -eva-equality-through-calls all -version 2>&1
echo "REGISTERED_OPTION_RC=$?"
