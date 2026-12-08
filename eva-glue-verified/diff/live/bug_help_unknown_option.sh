#!/usr/bin/env bash
# DEFECT: bug_help_unknown_option
# ROLE: bug
# ISSUE: 218
# C99: not applicable (help text)
# OBSERVED: frama-c -eva-help-options documents -eva-equality-through-calls-function as 'Overrides -eva-equality-call.', but -eva-equality-call is an unknown option (User Error)
# SOUND: the help refers to the registered option -eva-equality-through-calls
# RUN: help | sh
# EXPECT: help present -eva-equality-through-calls-function <f:none\|formals\|all> Propagate equalities through calls to specific functions\. Overrides -eva-equality-call\.
# EXPECT: help present UNKNOWN_OPTION_RC=1
# EXPECT: help present option `-eva-equality-call' is unknown
# #218 reproducer: the help text refers to an option that does not exist.
frama-c -eva-help-options 2>&1 | grep -A3 -e '-eva-equality-through-calls-function'
frama-c -eva-equality-call none 2>&1
echo "UNKNOWN_OPTION_RC=$?"
