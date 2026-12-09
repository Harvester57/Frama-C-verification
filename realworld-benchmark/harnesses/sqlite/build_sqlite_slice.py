#!/usr/bin/env python3
"""Deterministically slice a self-contained ~45k-55k LoC core subset from SQLite 3.47.2 amalgamation."""

from __future__ import annotations

import pathlib
import re
import sys

BEGIN_RE = re.compile(r"/\*+\s*Begin file (\S+)\s*\*+/")

# Core modules selected from SQLite 3.47.2 amalgamation:
# preamble + headers + core runtime/printf/utf/util/hash/bitvec/pcache/rowset/tokenize/keywordhash
OMIT_MODULES = {
    "os_win.c",
    "os_win.h",
    "mutex_w32.c",
    "os_unix.c",
    "mutex_unix.c",
    "threads.c",
    "mem2.c",
    "mem3.c",
    "mem5.c",
    "memdb.c",
}


def build_slice(src_path: pathlib.Path, out_path: pathlib.Path) -> tuple[int, list[str]]:
    lines = src_path.read_text(encoding="utf-8").splitlines(keepends=True)
    sections: list[tuple[str, int, int]] = []
    cur_name = "<preamble>"
    cur_start = 0
    for idx, line in enumerate(lines):
        m = BEGIN_RE.search(line)
        if m:
            sections.append((cur_name, cur_start, idx))
            cur_name = m.group(1)
            cur_start = idx
    sections.append((cur_name, cur_start, len(lines)))

    # Keep preamble through rowset.c (excluding platform/win/unix OS backends),
    # plus tokenize.c, keywordhash.h, and json.c if self-contained.
    keep_until_seen = False
    selected: list[str] = []
    kept_names: list[str] = []

    for name, start, end in sections:
        if name == "pager.c":
            keep_until_seen = True
        if not keep_until_seen:
            if name not in OMIT_MODULES:
                selected.extend(lines[start:end])
                kept_names.append(name)
        elif name in ("btreeInt.h", "btree.c", "tokenize.c", "keywordhash.h"):
            selected.extend(lines[start:end])
            kept_names.append(name)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("".join(selected), encoding="utf-8", newline="\n")
    return len(selected), kept_names


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: build_sqlite_slice.py <sqlite3.c> <out_slice.c>", file=sys.stderr)
        return 2
    nlines, names = build_slice(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]))
    print(f"sqlite slice: {nlines} lines across {len(names)} sections")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
