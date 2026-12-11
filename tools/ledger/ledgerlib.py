"""Evidence ledger: recompute every published figure from files committed in this repository.

Nothing here is declared by hand except the stage registry (`ledger/stages.toml`), which only names
stages. Every count is derived from sources: `rocq/Extract.v` (exported operations), the `.v` files
(statements), `rocq/rocq_report.json` (self-reported counts, kept for comparison only),
`docs/DEFECT_CATALOG.md` (catalog rows), `dropin-integration/` (patch layers) and the dated snapshot
of GitHub issue labels.

Output is deterministic: sorted keys, LF line endings, no timestamps.
"""

from __future__ import annotations

import json
import re
import subprocess
import tomllib
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
LEDGER_DIR = REPO_ROOT / "ledger"
REGISTRY_PATH = LEDGER_DIR / "stages.toml"
SNAPSHOT_PATH = LEDGER_DIR / "snapshots" / "github_issues.json"
CATALOG_PATH = REPO_ROOT / "docs" / "DEFECT_CATALOG.md"

# --------------------------------------------------------------------------- files


def tracked_files(root: Path, *patterns: str) -> list[str]:
    """Tracked files matching the git pathspecs, as sorted POSIX paths relative to `root`."""
    out = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", *patterns],
        capture_output=True,
        check=True,
    ).stdout.decode("utf-8")
    return sorted(p for p in out.split("\0") if p)


def read_text(path: Path) -> str:
    return path.read_bytes().decode("utf-8", errors="replace").replace("\r\n", "\n")


def dump_json(obj: Any) -> str:
    return json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=True) + "\n"


def write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


# --------------------------------------------------------------------------- Rocq lexing

_TOKEN = re.compile(r'"(?:[^"]|"")*"|\(\*|\*\)|[^"(*]+|[(*"]', re.S)


def strip_comments(src: str) -> str:
    """Remove Rocq comments, keeping line numbers. String literals are respected, so a realization
    such as "(*)" does not open a comment."""
    out: list[str] = []
    depth = 0
    for m in _TOKEN.finditer(src):
        tok = m.group(0)
        if tok == "(*":
            depth += 1
        elif tok == "*)" and depth > 0:
            depth -= 1
        elif depth == 0:
            out.append(tok)
        else:
            out.append("\n" * tok.count("\n"))
    return "".join(out)


_KINDS = "Theorem|Lemma|Corollary|Fact|Remark|Proposition|Example"
_START = re.compile(r"(?m)^[ \t]*(?:(?:Local|Global|Program|#\[[^\]]*\])\s+)*(" + _KINDS + r")\s+([A-Za-z_][\w']*)")
_SENTENCE_END = re.compile(r"\.(?=\s|$)")
_PROOF_END = re.compile(r"\b(Qed|Defined|Admitted|Abort)\s*\.")
_AXIOM_LIKE = {
    "Axiom": re.compile(r"(?m)^\s*(?:Local\s+|Global\s+)?Axioms?\b"),
    "Parameter": re.compile(r"(?m)^\s*(?:Local\s+|Global\s+)?Parameters?\b"),
    "Conjecture": re.compile(r"(?m)^\s*Conjectures?\b"),
}
_ADMITTED = re.compile(r"\bAdmitted\s*\.")
# Section-scoped assumptions: they become premises of every theorem that uses them.
_SECTION_ASSUMPTIONS = {
    "Hypothesis": re.compile(r"(?m)^\s*Hypothes[ie]s\b"),
    "Variable": re.compile(r"(?m)^\s*Variables?\b"),
    "Context": re.compile(r"(?m)^\s*Context\b"),
}


def scan_statements(src_nocomment: str) -> list[dict[str, Any]]:
    """Every `Theorem`/`Lemma`/... with a terminated proof in comment-free source."""
    found: list[dict[str, Any]] = []
    pos = 0
    while True:
        m = _START.search(src_nocomment, pos)
        if not m:
            break
        end_stmt = _SENTENCE_END.search(src_nocomment, m.end())
        if not end_stmt:
            break
        end_proof = _PROOF_END.search(src_nocomment, end_stmt.end())
        if not end_proof:
            break
        nxt = _START.search(src_nocomment, end_stmt.end())
        if nxt and nxt.start() < end_proof.start():
            # A statement with no proof terminator before the next statement: skip it, count nothing.
            pos = end_stmt.end()
            continue
        statement = re.sub(r"\s+", " ", src_nocomment[m.end() : end_stmt.start()]).strip()
        binders = statement.partition(":")[0].strip()
        found.append(
            {
                "kind": m.group(1),
                "name": m.group(2),
                "ended_by": end_proof.group(1),
                # Heuristic on the text of the statement: no `forall` and nothing bound before the colon.
                "no_quantifier_or_binder": not re.search(r"\bforall\b", statement) and not binders,
            }
        )
        pos = end_proof.end()
    return found


def census_of_files(root: Path, files: list[str]) -> dict[str, Any]:
    by_kind: Counter[str] = Counter()
    ended_by: Counter[str] = Counter()
    axiom_like: Counter[str] = Counter({k: 0 for k in _AXIOM_LIKE})
    section: Counter[str] = Counter({k: 0 for k in _SECTION_ASSUMPTIONS})
    closed = 0
    admitted = 0
    lines = 0
    for rel in files:
        raw = read_text(root / rel)
        lines += raw.count("\n")
        src = strip_comments(raw)
        for key, rx in _AXIOM_LIKE.items():
            axiom_like[key] += len(rx.findall(src))
        for key, rx in _SECTION_ASSUMPTIONS.items():
            section[key] += len(rx.findall(src))
        admitted += len(_ADMITTED.findall(src))
        for st in scan_statements(src):
            by_kind[st["kind"]] += 1
            ended_by[st["ended_by"]] += 1
            closed += int(st["no_quantifier_or_binder"])
    return {
        "files": len(files),
        "lines": lines,
        "total": sum(by_kind.values()),
        "by_kind": dict(sorted(by_kind.items())),
        "ended_by": dict(sorted(ended_by.items())),
        "no_quantifier_or_binder": closed,
        "admitted": admitted,
        "axiom_like": dict(sorted(axiom_like.items())),
        "section_assumptions": dict(sorted(section.items())),
    }


# --------------------------------------------------------------------------- exported operations

_IDENT = r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*"
_EXTRACTION = re.compile(
    r'(?m)^[ \t]*(?:Recursive\s+|Separate\s+)?Extraction\s+"([^"]+)"((?:\s+' + _IDENT + r")+)\s*\.(?=\s|$)"
)
_UPSTREAM_NAME = re.compile(r"upstream|buggy", re.I)
_VAL = re.compile(r"(?m)^\s*val\s+([a-z_][\w']*)\s*:")


def extraction_roots(root: Path, stage_dir: str) -> dict[str, Any]:
    """The identifiers a stage asks Rocq to extract: the one uniform, machine-readable definition of
    an exported operation. Names containing `upstream` or `buggy` are models of upstream behaviour."""
    commands: list[dict[str, Any]] = []
    for rel in tracked_files(root, f"{stage_dir}/rocq/*.v"):
        text = read_text(root / rel)
        if 'Extraction "' not in text:
            continue
        for m in _EXTRACTION.finditer(strip_comments(text)):
            commands.append({"source": rel, "target": m.group(1), "roots": m.group(2).split()})
    names: list[str] = []
    seen: set[str] = set()
    for cmd in commands:
        for qualified in cmd["roots"]:
            if qualified not in seen:
                seen.add(qualified)
                names.append(qualified.rsplit(".", 1)[-1])
    upstream_models = [n for n in names if _UPSTREAM_NAME.search(n)]
    interface_vals: set[str] = set()
    interfaces: list[str] = []
    for cmd in commands:
        base = Path(cmd["target"]).stem
        for rel in tracked_files(root, f"{stage_dir}/rocq/**/{base}.mli", f"{stage_dir}/rocq/{base}.mli"):
            if rel not in interfaces:
                interfaces.append(rel)
                interface_vals.update(_VAL.findall(read_text(root / rel)))
    return {
        "source": sorted({c["source"] for c in commands}),
        "target": sorted({c["target"] for c in commands}),
        "interface": sorted(interfaces),
        # In extraction order. Liveness inside Frama-C is recorded per name once it is measured (Phase 2).
        "stage_operations": [n for n in names if n not in upstream_models],
        "upstream_models": upstream_models,
        "liveness_class": "unmeasured",
        "roots": len(names),
        "upstream_model_roots": len(upstream_models),
        "roots_not_in_interface": sorted(n for n in names if interfaces and n not in interface_vals),
    }


# --------------------------------------------------------------------------- registry and reports


def load_registry() -> list[dict[str, Any]]:
    stages: list[dict[str, Any]] = tomllib.loads(read_text(REGISTRY_PATH))["stage"]
    numbers = [s["number"] for s in stages]
    if numbers != list(range(1, len(stages) + 1)):
        raise SystemExit("ledger/stages.toml: stage numbers must run 1..N in order")
    return stages


_REPORT_KEYS = (
    "exported_operations_count",
    "verified_operations_count",
    "upstream_operations_count",
    "theorem_count",
    "lemma_count",
    "admitted_count",
    "closed_under_global_context_count",
    "stdlib_reals_only_count",
    "stdlib_reals_and_compcert_count",
)


def self_report(root: Path, stage_dir: str) -> dict[str, Any]:
    """What the stage's own `rocq_report.json` says. Kept for comparison; never a published source."""
    found = tracked_files(root, f"{stage_dir}/rocq/rocq_report.json", f"{stage_dir}/diff/rocq_report.json")
    if not found:
        return {"path": None}
    data = json.loads(read_text(root / found[0]))
    out: dict[str, Any] = {"path": found[0]}
    for key in _REPORT_KEYS:
        if isinstance(data.get(key), int) and not isinstance(data.get(key), bool):
            out[key] = data[key]
    return out


# --------------------------------------------------------------------------- defect catalog

_CLASSES = (
    ("soundness", re.compile(r"^soundness", re.I)),
    (
        "crash_or_undefined_behaviour",
        re.compile(r"^(fatal|crash|abort|ub\b|undefined|segfault|sig|stack overflow|oom|memory)", re.I),
    ),
    ("non_termination", re.compile(r"^(non-?termination|hang|infinite|divergen)", re.I)),
    ("rejects_valid_code", re.compile(r"^(valid c|rejects? valid|rejected)", re.I)),
    ("precision_or_functional", re.compile(r"^(precision|functional|imprecis|completeness|cosmetic|usability)", re.I)),
)


def parse_catalog(root: Path, cores: list[str]) -> dict[str, Any]:
    """Rows of the hand-written catalog table. The class is the catalog's own label, not evidence."""
    rows = 0
    with_issue = 0
    without_issue = 0
    issues: set[int] = set()
    by_class: Counter[str] = Counter()
    by_core: Counter[str] = Counter()
    other_domain = 0
    unlabelled: list[str] = []
    for line in read_text(root / CATALOG_PATH.relative_to(REPO_ROOT)).split("\n"):
        if not line.startswith("| ") or line.startswith("| :") or line.startswith("| Domain "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cells) < 3:
            continue
        rows += 1
        refs = {int(n) for n in re.findall(r"#(\d+)", line)}
        with_issue += int(bool(refs))
        issues |= refs
        without_issue += int(not refs)
        label = re.sub(r"[`*]", "", cells[2]).strip()
        for name, rx in _CLASSES:
            if rx.search(label):
                by_class[name] += 1
                break
        else:
            by_class["other_label"] += 1
            unlabelled.append(label[:60])
        hit = [c for c in cores if re.search(r"`" + re.escape(c) + r"`", cells[0])]
        if hit:
            for core in hit:
                by_core[core] += 1
        else:
            other_domain += 1
    return {
        "path": "docs/DEFECT_CATALOG.md",
        "rows": rows,
        "rows_citing_an_issue": with_issue,
        "rows_citing_no_issue": without_issue,
        "distinct_issues_cited": len(issues),
        "issues_cited": sorted(issues),
        "rows_by_catalog_label": dict(sorted(by_class.items())),
        "other_labels_sample": sorted(set(unlabelled))[:12],
        "rows_by_core": dict(sorted(by_core.items())),
        "rows_outside_stage_cores": other_domain,
    }


def load_issue_snapshot() -> dict[str, Any]:
    """Dated snapshot of GitHub issue labels (refreshed by `snapshot_issues.py`, never by a build)."""
    if not SNAPSHOT_PATH.exists():
        return {"present": False}
    snap = json.loads(read_text(SNAPSHOT_PATH))
    labels: Counter[str] = Counter()
    states: Counter[str] = Counter()
    for issue in snap["issues"]:
        states[issue["state"].lower()] += 1
        for label in issue["labels"]:
            labels[label] += 1
    return {
        "present": True,
        "path": "ledger/snapshots/github_issues.json",
        "snapshot_date": snap["snapshot_date"],
        "issues": len(snap["issues"]),
        "by_state": dict(sorted(states.items())),
        "by_label": dict(sorted(labels.items())),
        "numbers": sorted(i["number"] for i in snap["issues"]),
    }


# --------------------------------------------------------------------------- assembling


def build_stage(root: Path, stage: dict[str, Any]) -> dict[str, Any]:
    stage_dir = stage["dir"]
    ops = extraction_roots(root, stage_dir)
    statements = census_of_files(root, tracked_files(root, f"{stage_dir}/*.v"))
    report = self_report(root, stage_dir)
    differences: list[str] = []
    if "exported_operations_count" in report and report["exported_operations_count"] != ops["roots"]:
        differences.append(
            f"extraction roots {ops['roots']} vs self-reported exported_operations_count {report['exported_operations_count']}"
        )
    if "exported_operations_count" not in report:
        differences.append("rocq_report.json has no exported_operations_count")
    for kind, key in (("Theorem", "theorem_count"), ("Lemma", "lemma_count")):
        counted = statements["by_kind"].get(kind, 0)
        if key in report and report[key] != counted:
            differences.append(f"{kind} statements {counted} vs self-reported {key} {report[key]}")
    return {
        "number": stage["number"],
        "core": stage["core"],
        "dir": stage_dir,
        "operations": ops,
        "statements": statements,
        "self_report": report,
        "differences_from_self_report": differences,
    }


def build_all(root: Path = REPO_ROOT) -> dict[str, dict[str, Any]]:
    """Every generated ledger file, keyed by its path relative to the repository root."""
    registry = load_registry()
    files: dict[str, dict[str, Any]] = {}
    stages = [build_stage(root, s) for s in registry]
    for st in stages:
        files[f"ledger/stages/{st['dir']}.json"] = st

    kinds: Counter[str] = Counter()
    for st in stages:
        kinds.update(st["statements"]["by_kind"])
    patches = tracked_files(root, "dropin-integration/*.patch")
    catalog = parse_catalog(root, [s["core"] for s in registry])
    snapshot = load_issue_snapshot()
    cited = set(catalog.pop("issues_cited"))
    numbers = set(snapshot.pop("numbers", []))
    if snapshot["present"]:
        catalog["cited_issues_missing_from_snapshot"] = sorted(cited - numbers)
        catalog["snapshot_issues_cited_by_no_row"] = len(numbers - cited)
    summary = {
        "stages": len(stages),
        "operations": {
            "rule": 'identifiers named in each stage\'s `Extraction "..."` command (rocq/Extract.v)',
            "roots": sum(st["operations"]["roots"] for st in stages),
            "upstream_model_roots": sum(st["operations"]["upstream_model_roots"] for st in stages),
            "stages_without_extraction_command": sorted(st["dir"] for st in stages if not st["operations"]["roots"]),
            "roots_not_in_interface": sum(len(st["operations"]["roots_not_in_interface"]) for st in stages),
            "liveness_class": {"unmeasured": sum(st["operations"]["roots"] for st in stages)},
            "self_reported_exported_operations": {
                "stages_reporting": sum(1 for st in stages if "exported_operations_count" in st["self_report"]),
                "sum": sum(st["self_report"].get("exported_operations_count", 0) for st in stages),
            },
        },
        "statements": {
            "scope": "tracked .v files under the stage directories",
            "files": sum(st["statements"]["files"] for st in stages),
            "lines": sum(st["statements"]["lines"] for st in stages),
            "total": sum(st["statements"]["total"] for st in stages),
            "by_kind": dict(sorted(kinds.items())),
            "no_quantifier_or_binder": sum(st["statements"]["no_quantifier_or_binder"] for st in stages),
            "admitted": sum(st["statements"]["admitted"] for st in stages),
            "axiom_like": {k: sum(st["statements"]["axiom_like"][k] for st in stages) for k in sorted(_AXIOM_LIKE)},
            "section_assumptions": {
                k: sum(st["statements"]["section_assumptions"][k] for st in stages)
                for k in sorted(_SECTION_ASSUMPTIONS)
            },
        },
        "stages_differing_from_self_report": sorted(st["dir"] for st in stages if st["differences_from_self_report"]),
        "catalog": catalog,
        "github_issues": snapshot,
        "integration": {
            "patch_files": len(patches),
            "patch_layers": len({p.split("/")[1] for p in patches}),
            "issues_fixed": "not recomputable: no machine-readable list ties an issue to its fix",
            "upstream_test_suites": "not recomputable: no committed aggregate of the per-layer comparison reports",
        },
    }
    files["ledger/summary.json"] = summary
    return files


def stale_files(root: Path = REPO_ROOT) -> list[str]:
    """Ledger files whose committed content differs from a fresh build (or that should not exist)."""
    fresh = {path: dump_json(obj) for path, obj in build_all(root).items()}
    stale = [path for path, text in fresh.items() if not (root / path).exists() or read_text(root / path) != text]
    for rel in tracked_files(root, "ledger/stages/*.json"):
        if rel not in fresh:
            stale.append(rel)
    return sorted(stale)
