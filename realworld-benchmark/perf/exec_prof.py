#!/usr/bin/env python3
"""Minimal exec wrapper that arms ITIMER_PROF before execvp into frama-c.

Linux preserves ITIMER_PROF across execve(2), allowing pure-stdlib
dropin_profile.cmxs (which registers Sys.sigprof without Unix) to sample
exact OCaml CPU callstacks at the requested frequency even inside
unprivileged --network=none containers.

Usage:
    exec_prof.py <cpu_hz> <cmd> [args...]
"""

from __future__ import annotations

import os
import signal
import sys


def main() -> int:
    if len(sys.argv) < 3:
        sys.stderr.write("usage: exec_prof.py <cpu_hz> <cmd> [args...]\n")
        return 2
    hz = float(sys.argv[1])
    cmd = sys.argv[2:]
    if hz > 0.0:
        interval = 1.0 / hz
        # Ignore SIGPROF in the brief window before dropin_profile.cmxs loads
        # and installs its OCaml handler; OCaml's Sys.set_signal replaces it.
        signal.signal(signal.SIGPROF, signal.SIG_IGN)
        signal.setitimer(signal.ITIMER_PROF, interval, interval)
    os.execvp(cmd[0], cmd)
    return 127


if __name__ == "__main__":
    raise SystemExit(main())
