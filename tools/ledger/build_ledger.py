"""Rebuild the evidence ledger under `ledger/`, or check that the committed ledger is current.

python tools/ledger/build_ledger.py            # rewrite ledger/stages/*.json and ledger/summary.json
python tools/ledger/build_ledger.py --check    # exit 1 if a rebuild would change anything
"""

from __future__ import annotations

import sys

import ledgerlib


def main(argv: list[str]) -> int:
    if "--check" in argv:
        stale = ledgerlib.stale_files()
        for path in stale:
            print(f"stale: {path}")
        if stale:
            print("ledger is out of date: run `python tools/ledger/build_ledger.py`")
            return 1
        print("ledger is current")
        return 0
    files = ledgerlib.build_all()
    for path, obj in files.items():
        ledgerlib.write_text(ledgerlib.REPO_ROOT / path, ledgerlib.dump_json(obj))
    summary = files["ledger/summary.json"]
    print(
        f"wrote {len(files)} files: {summary['stages']} stages, {summary['operations']['roots']} extraction roots, "
        f"{summary['statements']['total']} statements"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
