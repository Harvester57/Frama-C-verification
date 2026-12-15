"""A mutant of a committed mutation report is killed by a statement of a file that reads the mutated one.

A mutant can only break statements of its own file and of the files that import it, directly or not. A
kill by a statement anywhere else means the build did not see the mutant alone: a file of an earlier
mutant still in place, or its failed build given back. A first run of logic-eval-ext-verified ended that
way (85 mutants after the last one of Lifetime.v were killed by Lifetime.v's apply_frees_sound) and its
end-of-run control refused it; this test keeps such a report out of the ledger even when the control
passes.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
import ledgerlib  # noqa: E402

pytestmark = pytest.mark.unit

MUTATION_DIR = "ledger/review/mutation"
REQUIRE = re.compile(r"Require\s+(?:Import\s+|Export\s+)?([^.]*(?:\.[A-Za-z_][\w']*)*)\s*\.")
NAME = re.compile(r"[A-Za-z_][\w']*")


def readers_of(root: Path, stage: str) -> dict[str, set[str]]:
    """For each file of the stage, by its stem: itself and the files of the stage that import it."""
    files = {path.stem: path for path in sorted((root / stage / "rocq").glob("*.v"))}
    imports = {
        stem: {
            name
            for match in REQUIRE.finditer(path.read_text(encoding="utf-8", errors="replace"))
            for name in NAME.findall(match.group(1))
            if name in files
        }
        for stem, path in files.items()
    }
    readers = {stem: {stem} for stem in files}
    changed = True
    while changed:
        changed = False
        for stem in files:
            for other, needs in imports.items():
                if other not in readers[stem] and needs & readers[stem]:
                    readers[stem].add(other)
                    changed = True
    return readers


def killers(row: dict[str, object]) -> set[str]:
    entries = row.get("killed_by") or []
    assert isinstance(entries, list)
    return {Path(str(entry["file"])).stem for entry in entries}


@pytest.mark.parametrize(
    "report", sorted(p.name for p in (ledgerlib.REPO_ROOT / MUTATION_DIR).glob("*.json")), ids=lambda name: name
)
def test_each_kill_comes_from_a_file_that_reads_the_mutated_one(report: str) -> None:
    root = ledgerlib.REPO_ROOT
    data = json.loads(ledgerlib.read_text(root / MUTATION_DIR / report))
    readers = readers_of(root, data["stage"])
    stray = []
    for row in data["mutants"]:
        if row["outcome"] != "killed":
            continue
        stem = Path(row["file"]).stem
        files = killers(row)
        if files and not files & readers.get(stem, {stem}):
            stray.append((row["id"], row["file"], sorted(files)))
    assert not stray, f"{report}: killed by a statement of a file that does not read the mutated one: {stray[:5]}"
