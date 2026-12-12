"""Gate on the extraction realizations: exit 1 when a directive has no verdict or when the extracted
OCaml uses a realization that does not compute its Rocq function and the use is not on record.

python tools/ledger/check_extraction.py

Verdicts come from `ledger/extraction_probe.json` (run against Rocq, see `realization_probe.py`) and
from the reviewed list `ledger/extraction_allowlist.toml`. See `extraction.py`.
"""

from __future__ import annotations

import sys

import extraction
import ledgerlib


def main() -> int:
    report = extraction.build(ledgerlib.REPO_ROOT)
    lines = extraction.problem_lines(report)
    for line in lines:
        print(line)
    verdicts = ", ".join(f"{n} {v}" for v, n in report["verdicts"].items())
    print(f"{report['directives']} extraction directives in {report['extraction_files']} files: {verdicts}")
    if lines:
        print(f"extraction realizations: {len(lines)} problems")
        return 1
    live = sum(1 for f in report["findings"] if f["live"])
    print(
        f"extraction realizations: every directive has a verdict; {live} uses of a non-faithful realization are on "
        f"record and {len(report['unsettled'])} shared-text cases are not settled (pinned)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
