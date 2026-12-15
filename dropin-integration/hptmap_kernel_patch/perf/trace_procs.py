"""Reduce a dune trace (csexp, dune 3.24) to one row per finished process.

    python3 trace_procs.py TRACE OUT.json

Each row holds prog, dir, args, wall, user, sys, maxrss_kb and exit. `maxrss_kb` is what dune
records; for the `wtests.exe` processes of ptests it does not separate the analysed program from
other processes, so compare_traces.py does not use it.
"""

from __future__ import annotations

import json
import sys
from typing import Any


def parse(data: bytes) -> list[Any]:
    """Canonical s-expressions: the top-level sequence, atoms as bytes."""
    stack: list[list[Any]] = [[]]
    i, n = 0, len(data)
    while i < n:
        c = data[i]
        if c == 0x28:
            stack.append([])
            i += 1
        elif c == 0x29:
            done = stack.pop()
            stack[-1].append(done)
            i += 1
        elif 0x30 <= c <= 0x39:
            j = data.index(b":", i)
            ln = int(data[i:j])
            stack[-1].append(data[j + 1 : j + 1 + ln])
            i = j + 1 + ln
        else:
            i += 1
    return stack[0]


def field(lst: list[Any], name: bytes) -> list[Any] | None:
    for x in lst:
        if isinstance(x, list) and x and x[0] == name:
            return x[1:]
    return None


def rows(path: str) -> list[dict[str, Any]]:
    with open(path, "rb") as f:
        data = f.read()
    if data.lstrip()[:1] == b"[":
        return json.loads(data)
    out = []
    for ev in parse(data):
        if not (isinstance(ev, list) and len(ev) > 2 and ev[0] == b"process" and ev[1] == b"finish"):
            continue
        rest = ev[3:]
        pargs = field(rest, b"process_args")
        args = [a.decode("utf-8", "replace") for a in pargs[0]] if pargs else []
        prog = (field(rest, b"prog") or [b"?"])[0].decode()
        d = (field(rest, b"dir") or [b"?"])[0].decode()
        ru = field(rest, b"rusage")
        user = sysc = rss = None
        if ru:
            r = ru[0]
            user = int((field(r, b"user_cpu_time") or [b"0"])[0]) / 1e9
            sysc = int((field(r, b"system_cpu_time") or [b"0"])[0]) / 1e9
            rss = int((field(r, b"maxrss") or [b"0"])[0])
        ex = field(rest, b"exit")
        out.append(
            {
                "prog": prog,
                "dir": d,
                "args": args,
                "wall": int(ev[2][1]) / 1e9,
                "user": user,
                "sys": sysc,
                "maxrss_kb": rss,
                "exit": ex[0].decode() if ex else None,
            }
        )
    return out


if __name__ == "__main__":
    r = rows(sys.argv[1])
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(r, f, indent=0)
    print(len(r), "processes")
