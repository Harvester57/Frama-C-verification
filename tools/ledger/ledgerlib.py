"""Evidence ledger: recompute every published figure from files committed in this repository.

Nothing here is declared by hand except the stage registry (`ledger/stages.toml`), which only names
stages. Every count is derived from sources: `rocq/Extract.v` (exported operations), the `.v` files
(statements), `rocq/rocq_report.json` (self-reported counts: compared with the sources, and relayed
under that label where the ledger cannot recompute them),
`docs/DEFECT_CATALOG.md` (catalog rows), `dropin-integration/` (patch layers) and the dated snapshot
of GitHub issue labels.

Output is deterministic: sorted keys, LF line endings, no timestamps.
"""

from __future__ import annotations

import hashlib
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
# The hand-written rows and notes of the catalog. docs/DEFECT_CATALOG.md is generated: render_docs.py copies
# this file into its `catalog-rows` block.
CATALOG_PATH = REPO_ROOT / "ledger" / "catalog_rows.md"
CATALOG_DOC = REPO_ROOT / "docs" / "DEFECT_CATALOG.md"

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


def census_of_files(root: Path, files: list[str], per_file: dict[str, Counter[str]] | None = None) -> dict[str, Any]:
    """Statement census of `.v` files. `per_file`, when given, receives the counts by kind under
    each file's base name (files sharing a base name are added together)."""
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
            if per_file is not None:
                per_file.setdefault(rel.rsplit("/", 1)[-1], Counter())[st["kind"]] += 1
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
    """The identifiers a stage asks Rocq to extract in `rocq/Extract.v`: the one uniform,
    machine-readable definition of a Frama-C-facing exported operation (differential-only
    extractions in `rocq/ExtractDiff.v` are excluded). Names containing `upstream` or `buggy`
    are models of upstream behaviour."""
    commands: list[dict[str, Any]] = []
    for rel in tracked_files(root, f"{stage_dir}/rocq/Extract.v"):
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
        # In extraction order. What the verified fork does with each name is joined by `build_all` (`liveness`).
        "stage_operations": [n for n in names if n not in upstream_models],
        "upstream_models": upstream_models,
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


def _count(value: Any) -> int | None:
    return value if isinstance(value, int) and not isinstance(value, bool) else None


def relayed_audit(root: Path, stage_dir: str, per_file: dict[str, Counter[str]]) -> dict[str, Any]:
    """The `Print Assumptions` audit as the stage's committed report states it.

    The ledger does not run Rocq, so these figures are relayed, not recomputed, and are published
    only under that label. What the ledger does compute is whether the report still describes the
    committed sources: its per-file Theorem and Lemma counts are compared with the scanner's.
    A report that fits none of the known layouts stops the build."""
    found = tracked_files(root, f"{stage_dir}/rocq/rocq_report.json", f"{stage_dir}/diff/rocq_report.json")
    if not found:
        raise SystemExit(f"{stage_dir}: no rocq_report.json to relay the assumption audit from")
    data = json.loads(read_text(root / found[0]))
    nested = data.get("axiom_audit")
    unexpected: Any
    if _count(data.get("closed_under_global_context_count")) is not None:
        layout = "counts"
        closed = data["closed_under_global_context_count"]
        reals = _count(data.get("stdlib_reals_only_count"))
        both = _count(data.get("stdlib_reals_and_compcert_count"))
        unexpected = data.get("unexpected_axioms")
        audited = _count(data.get("assumptions_checked"))
    elif isinstance(nested, dict) and _count(nested.get("closed_under_global_context")) is not None:
        layout = "axiom_audit"
        closed = nested["closed_under_global_context"]
        reals = _count(nested.get("stdlib_4_axioms_only"))
        both = _count(nested.get("stdlib_4_plus_compcert_events"))
        unexpected = nested.get("unexpected_axioms")
        audited = None
    elif (
        data.get("axiom_check_status") == "closed_under_global_context"
        and data.get("zero_axioms") is True
        and _count(data.get("assumptions_checked")) is not None
    ):
        layout = "all_closed"
        closed = data["assumptions_checked"]
        reals = both = None
        unexpected = []
        audited = closed
    else:
        raise SystemExit(f"{found[0]}: the assumption audit fits no known report layout")

    differing: list[str] = []
    for key, kind in (("theorems_by_file", "Theorem"), ("lemmas_by_file", "Lemma")):
        reported: Counter[str] = Counter()
        for name, value in (data.get(key) or {}).items():
            reported[name.rsplit("/", 1)[-1]] += _count(value) or 0
        for name in sorted(set(reported) | {n for n, kinds in per_file.items() if kinds[kind]}):
            in_sources = per_file[name][kind] if name in per_file else 0
            if reported[name] != in_sources:
                differing.append(f"{name}: {reported[name]} {kind} reported, {in_sources} in sources")
    theorems = _count(data.get("theorem_count"))
    allowed = data.get("allowed_stdlib_reals_axioms")
    class_sum = closed + (reals or 0) + (both or 0)
    return {
        "path": found[0],
        "layout": layout,
        "theorems_reported": theorems
        if theorems is not None
        else sum(_count(v) or 0 for v in (data.get("theorems_by_file") or {}).values()),
        "audited": audited if audited is not None else class_sum,
        "audited_is_class_sum": audited is None,
        "closed": closed,
        "stdlib_reals_only": reals,
        "stdlib_reals_and_compcert": both,
        "unexpected": len(unexpected) if isinstance(unexpected, list) else None,
        "classes_sum_to_audited": class_sum == (audited if audited is not None else class_sum),
        "allowed_axioms": sorted(allowed) if isinstance(allowed, list) else None,
        "files_differing_from_sources": len({d.split(":", 1)[0] for d in differing}),
        "differences_sample": differing[:6],
    }


_SHIM = re.compile(r"shim[^/]*\.(?:ml|mli|c|h)$")
# An axiom of a Cameleer/Why3 specification file: `(*@ axiom name: ... *)`.
_GOSPEL_AXIOM = re.compile(r"(?m)^\s*\(\*@\s*axiom\s+\w+")


def shim_files(root: Path, stage_dir: str) -> list[dict[str, Any]]:
    """Hand-written files linked with the extracted code (`rocq/*shim*`), with their digest."""
    out: list[dict[str, Any]] = []
    for rel in tracked_files(root, f"{stage_dir}/rocq/*"):
        if rel.count("/") == 2 and _SHIM.search(rel):
            raw = (root / rel).read_bytes().replace(b"\r\n", b"\n")
            out.append({"path": rel, "lines": raw.count(b"\n"), "sha256": hashlib.sha256(raw).hexdigest()})
    return out


def dropin_sources(root: Path) -> dict[str, str]:
    """OCaml text that the drop-in layers add to Frama-C: the added lines of each tracked patch and
    the tracked `.ml`/`.mli` files under `dropin-integration/`, tests excluded."""
    texts: dict[str, str] = {}
    for rel in tracked_files(root, "dropin-integration/*.patch", "dropin-integration/*.ml", "dropin-integration/*.mli"):
        if "/tests/" in rel:
            continue
        text = read_text(root / rel)
        if rel.endswith(".patch"):
            text = "\n".join(
                line[1:] for line in text.split("\n") if line.startswith("+") and not line.startswith("+++")
            )
        texts[rel] = text
    return texts


def dropin_references(targets: list[str], sources: dict[str, str]) -> dict[str, Any]:
    """Which drop-in sources name a module extracted by the stage. Naming is a static fact about the
    text; it does not show that the module runs, or on what data."""
    modules = sorted({Path(t).stem[:1].upper() + Path(t).stem[1:] for t in targets})
    if not modules:
        return {"extracted_modules": [], "files_naming_a_module": 0, "layers": []}
    pattern = re.compile(r"\b(?:" + "|".join(re.escape(m) for m in modules) + r")\b")
    hits = sorted(rel for rel, text in sources.items() if pattern.search(text))
    return {
        "extracted_modules": modules,
        "files_naming_a_module": len(hits),
        "layers": sorted({rel.split("/")[1] for rel in hits}),
    }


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


_GENERATED_BLOCK = re.compile(r"<!-- BEGIN GENERATED: \S+ .*?<!-- END GENERATED: [^>]*-->", re.S)


_LEADING_COMMENT = re.compile(r"\A<!--.*?-->\n", re.S)


def catalog_lines(root: Path) -> list[str]:
    """Lines of the hand-written catalog (`ledger/catalog_rows.md`). It holds no generated block; were one
    added, it would be left out, since a ledger that read its own rendering back would change with each one."""
    return _GENERATED_BLOCK.sub("", read_text(root / CATALOG_PATH.relative_to(REPO_ROOT))).split("\n")


def catalog_body(root: Path) -> str:
    """The hand-written catalog without its leading comment: the `catalog-rows` block of the document."""
    return _LEADING_COMMENT.sub("", read_text(root / CATALOG_PATH.relative_to(REPO_ROOT))).strip("\n")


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
    for line in catalog_lines(root):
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
        "path": "ledger/catalog_rows.md",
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


# Companion directories (not stages) whose committed reports the root README relays:
# {companion: {report path: [fields read, as dotted paths]}}. A report or a field that is missing
# stops the build, so a figure cannot outlive the report that states it.
COMPANION_REPORTS: dict[str, dict[str, list[str]]] = {
    "cil-clight-bridge": {
        "cil-clight-bridge/reports/certc_report.json": [
            "status",
            "showcase_passed",
            "showcase_total",
            "realworld_passed",
            "realworld_total",
            "multitu_passed",
            "multitu_total",
            "cross_arch_matrix_passed",
            "cross_arch_matrix_total",
            "adversarial_passed",
            "adversarial_total",
            "certified_eva_summary.certified_eva_functions",
            "certified_eva_summary.total_functions_validated",
            "realworld_certified_eva_summary.certified_eva_functions",
            "realworld_certified_eva_summary.total_functions_validated",
            "multitu_certified_eva_summary.certified_eva_functions",
            "multitu_certified_eva_summary.total_functions_validated",
        ],
        "cil-clight-bridge/reports/certc_corpus_rate.json": [
            "total_files",
            "certified",
            "certification_rate_pct",
            "certified_eva_certified",
            "ptests.total_files",
            "ptests.certified",
            "ptests.certification_rate_pct",
            "ptests.preprocess_clean_total",
            "ptests.preprocess_clean_rate_pct",
            "ptests.certified_eva_certified",
            "realworld_benchmark.total_files",
            "realworld_benchmark.total_translation_units",
            "realworld_benchmark.certified",
            "realworld_benchmark.certification_rate_pct",
            "realworld_benchmark.timeouts",
            "realworld_benchmark.compcert_suite.certified",
            "realworld_benchmark.compcert_suite.suite_targets_total",
            "realworld_benchmark.compcert_suite.denominator_total_realworld_targets",
            "realworld_benchmark.compcert_suite.certification_rate_pct_of_realworld_19",
            "realworld_benchmark.compcert_eligible_tus.certified_all_tus",
            "realworld_benchmark.compcert_eligible_tus.compcert_eligible_total",
            "realworld_benchmark.compcert_eligible_tus.certified_upstream_library_tus",
            "realworld_benchmark.compcert_eligible_tus.upstream_library_compcert_eligible",
        ],
    },
    "wp-why3-proofcheck": {
        "wp-why3-proofcheck/rocq/rocq_report.json": [
            "status",
            "mlw_files_covered",
            "mlw_files_total",
            "why3_obligations.total",
            "audited_theorems_total",
            "closed_under_global_context",
            "stdlib_reals_only",
            "admitted_count",
        ],
        "wp-why3-proofcheck/reports/wp_proofcheck_report.json": [
            "status",
            "summary.benchmarks_certified",
            "summary.benchmarks_total",
            "summary.vcs_emitted_total",
            "summary.vcs_rocq_replayed",
            "summary.vcs_smt_proof_checked",
            "summary.vcs_uncertified",
            "summary.negative_cases_rejected",
            "summary.negative_cases_total",
        ],
    },
    "realworld-benchmark": {
        "realworld-benchmark/reports/realworld_bench_v5_stagec_report.json": [
            "metadata.target_count",
            "metadata.paired_runs_count",
            "metadata.skipped_runs_count",
            "axis1_soundness.soundness_direction_pairs",
            "axis1_soundness.total_soundness_property_flips",
            "axis1_soundness.reverse_direction_pairs",
            "axis1_soundness.total_reverse_property_flips",
            "axis2_stability.vanilla_failures",
            "axis2_stability.verified_failures",
            "axis2_stability.verified_new_crashes",
            *(
                f"axis3_scaling.by_profile.{profile}.{field}"
                for profile in ("core-eva-rte", "full-domains-eva", "full-domains-eva-no-multidim", "wp-and-slicing")
                for field in ("completed_pairs", "wall_ratio_median", "rss_ratio_median")
            ),
        ],
    },
    "aes128-case-study": {
        "aes128-case-study/reports/aes128_case_study_report.json": [
            "status",
            "pillars.rocq.theorems_audited",
            "pillars.rocq.admitted_count",
            "pillars.wp_replay.goals_valid_json",
            "pillars.wp_replay.goals_total_json",
            "pillars.wp_replay.log_proved",
            "pillars.wp_replay.log_total",
            "pillars.mutants.mutants_total",
            "pillars.mutants.wp_rejected_count",
            "pillars.mutants.kat_rejected_count",
            "pillars.compcert_cert.kat_matrix_passed",
            "pillars.compcert_cert.kat_matrix_total",
            "pillars.compcert_cert.fc_certc_passed",
            "pillars.compcert_cert.fc_certc_total",
        ],
        "aes128-case-study/reports/wp_upstream_cross_replay_report.json": [
            "status",
            "goals_valid_json",
            "goals_total_json",
        ],
    },
    "p384-case-study": {
        "p384-case-study/reports/p384_case_study_report.json": [
            "status",
            "pillars.rocq.theorems_audited",
            "pillars.rocq.admitted_count",
            "pillars.wp_replay.goals_valid_json",
            "pillars.wp_replay.goals_total_json",
            "pillars.wp_replay.log_proved",
            "pillars.wp_replay.log_total",
            "pillars.mutants.mutants_total",
            "pillars.mutants.wp_rejected_count",
            "pillars.mutants.kat_rejected_count",
            "pillars.compcert_cert.kat_matrix_passed",
            "pillars.compcert_cert.kat_matrix_total",
            "pillars.compcert_cert.fc_certc_passed",
            "pillars.compcert_cert.fc_certc_total",
        ],
        "p384-case-study/reports/wp_upstream_cross_replay_report.json": [
            "status",
            "goals_valid_json",
            "goals_total_json",
        ],
    },
    "sha3-kdf-case-study": {
        "sha3-kdf-case-study/reports/sha3_kdf_case_study_report.json": [
            "status",
            "pillars.rocq.theorems_audited",
            "pillars.rocq.admitted_count",
            "pillars.wp_replay.goals_valid_json",
            "pillars.wp_replay.goals_total_json",
            "pillars.wp_replay.log_proved",
            "pillars.wp_replay.log_total",
            "pillars.mutants.mutants_total",
            "pillars.mutants.wp_rejected_count",
            "pillars.mutants.kat_rejected_count",
            "pillars.compcert_cert.kat_matrix_passed",
            "pillars.compcert_cert.kat_matrix_total",
            "pillars.compcert_cert.fc_certc_passed",
            "pillars.compcert_cert.fc_certc_total",
        ],
        "sha3-kdf-case-study/reports/wp_upstream_cross_replay_report.json": [
            "status",
            "goals_valid_json",
            "goals_total_json",
        ],
    },
    "mlkem1024-case-study": {
        "mlkem1024-case-study/reports/mlkem1024_case_study_report.json": [
            "status",
            "pillars.rocq.theorems_audited",
            "pillars.rocq.admitted_count",
            "pillars.wp_replay.goals_valid_json",
            "pillars.wp_replay.goals_total_json",
            "pillars.wp_replay.log_proved",
            "pillars.wp_replay.log_total",
            "pillars.mutants.mutants_total",
            "pillars.mutants.wp_rejected_count",
            "pillars.mutants.kat_rejected_count",
            "pillars.compcert_cert.kat_matrix_passed",
            "pillars.compcert_cert.kat_matrix_total",
            "pillars.compcert_cert.fc_certc_passed",
            "pillars.compcert_cert.fc_certc_total",
        ],
        "mlkem1024-case-study/reports/wp_upstream_cross_replay_report.json": [
            "status",
            "goals_valid_json",
            "goals_total_json",
        ],
    },
    "ecgdsa-case-study": {
        "ecgdsa-case-study/reports/ecgdsa_case_study_report.json": [
            "status",
            "pillars.rocq.theorems_audited",
            "pillars.rocq.admitted_count",
            "pillars.wp_replay.goals_valid_json",
            "pillars.wp_replay.goals_total_json",
            "pillars.wp_replay.log_proved",
            "pillars.wp_replay.log_total",
            "pillars.mutants.mutants_total",
            "pillars.mutants.wp_rejected_count",
            "pillars.mutants.kat_rejected_count",
            "pillars.compcert_cert.kat_matrix_passed",
            "pillars.compcert_cert.kat_matrix_total",
            "pillars.compcert_cert.fc_certc_passed",
            "pillars.compcert_cert.fc_certc_total",
        ],
        "ecgdsa-case-study/reports/wp_upstream_cross_replay_report.json": [
            "status",
            "goals_valid_json",
            "goals_total_json",
        ],
    },
}


def companion_reports(root: Path) -> dict[str, dict[str, dict[str, Any]]]:
    """The registered fields of the registered companion reports, copied as they are."""
    out: dict[str, dict[str, dict[str, Any]]] = {}
    for companion, reports in COMPANION_REPORTS.items():
        out[companion] = {}
        for rel, fields in reports.items():
            if rel not in tracked_files(root, rel):
                raise SystemExit(f"companion report {rel} is not a tracked file")
            data = json.loads(read_text(root / rel))
            values: dict[str, Any] = {}
            for field in fields:
                node: Any = data
                for part in field.split("."):
                    if not isinstance(node, dict) or part not in node:
                        raise SystemExit(f"{rel}: field `{field}` is missing")
                    node = node[part]
                if isinstance(node, (dict, list)) or node is None:
                    raise SystemExit(f"{rel}: field `{field}` is not a plain value")
                values[field] = node
            out[companion][rel] = values
    return out


def build_stage(root: Path, stage: dict[str, Any], dropin: dict[str, str]) -> dict[str, Any]:
    stage_dir = stage["dir"]
    ops = extraction_roots(root, stage_dir)
    per_file: dict[str, Counter[str]] = {}
    statements = census_of_files(root, tracked_files(root, f"{stage_dir}/*.v"), per_file)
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
        "relayed_audit": relayed_audit(root, stage_dir, per_file),
        "audit_document": next(
            iter(
                tracked_files(root, f"{stage_dir}/TCB_AUDIT.md")
                or tracked_files(root, f"{stage_dir}/COMPARISON.md")
                or tracked_files(root, f"{stage_dir}/README.md")
            ),
            None,
        ),
        "shims": shim_files(root, stage_dir),
        "dropin": dropin_references(ops["target"], dropin),
    }


def build_all(root: Path = REPO_ROOT) -> dict[str, dict[str, Any]]:
    """Every generated ledger file, keyed by its path relative to the repository root."""
    registry = load_registry()
    files: dict[str, dict[str, Any]] = {}
    dropin = dropin_sources(root)
    stages = [build_stage(root, s, dropin) for s in registry]
    import hooks  # imported here for the same reason
    import liveness  # imported here for the same reason
    import replays  # imported here for the same reason
    import scope  # imported here: `scope` reads this module

    described = scope.build(root, [s["dir"] for s in registry])
    replayed = replays.build(root, [s["dir"] for s in registry])
    hooked = hooks.build(root)
    lived = liveness.build(root, stages)
    for st in stages:
        # The class of each operation in the verified fork, from the two committed measurements of it.
        st["operations"]["liveness"] = lived["by_stage"][st["dir"]]
        st["scope"] = described[st["dir"]]
        st["replay"] = replayed["by_stage"].get(st["dir"], {})
        # What the hand-written hook tables say is called; not a measurement of what runs.
        st["hook_tables"] = hooked["by_stage"].get(st["dir"], {"rows": 0, "functions_named": []})
        files[f"ledger/stages/{st['dir']}.json"] = st

    audits = [st["relayed_audit"] for st in stages]
    allowed: Counter[str] = Counter()
    for audit in audits:
        allowed.update(audit["allowed_axioms"] or [])
    shim_groups: dict[tuple[str, str], dict[str, Any]] = {}
    for st in stages:
        for shim in st["shims"]:
            name = shim["path"].rsplit("/", 1)[-1]
            group = shim_groups.setdefault(
                (name, shim["sha256"]), {"name": name, "sha256": shim["sha256"], "lines": shim["lines"], "stages": 0}
            )
            group["stages"] += 1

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
            # Classes of the stage operations; the models of upstream behaviour are not classified.
            "liveness_class": lived["classes"],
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
        "relayed_audit": {
            "kind": "relayed from each stage's rocq_report.json; the ledger does not run Rocq",
            "theorems_reported": sum(a["theorems_reported"] for a in audits),
            "audited": sum(a["audited"] for a in audits),
            "closed": sum(a["closed"] for a in audits),
            "stdlib_reals_only": sum(a["stdlib_reals_only"] or 0 for a in audits),
            "stdlib_reals_and_compcert": sum(a["stdlib_reals_and_compcert"] or 0 for a in audits),
            "unexpected": sum(a["unexpected"] or 0 for a in audits),
            "stages_not_reporting_unexpected": sorted(
                st["dir"] for st in stages if st["relayed_audit"]["unexpected"] is None
            ),
            "stages_whose_classes_do_not_sum": sorted(
                st["dir"] for st in stages if not st["relayed_audit"]["classes_sum_to_audited"]
            ),
            "stages_whose_report_differs_from_sources": sorted(
                st["dir"] for st in stages if st["relayed_audit"]["files_differing_from_sources"]
            ),
            "stages_auditing_fewer_theorems_than_reported": sorted(
                st["dir"] for st in stages if st["relayed_audit"]["audited"] < st["relayed_audit"]["theorems_reported"]
            ),
            "allowed_axioms": dict(sorted(allowed.items())),
            "stages_listing_no_allowed_axioms": sorted(
                st["dir"] for st in stages if st["relayed_audit"]["allowed_axioms"] is None
            ),
        },
        "shims": sorted(shim_groups.values(), key=lambda g: (-g["stages"], g["name"], g["sha256"])),
        "cameleer_axioms": {
            rel: len(_GOSPEL_AXIOM.findall(read_text(root / rel)))
            for rel in tracked_files(root, "*-verified/cameleer/*.mli")
        },
        "catalog": catalog,
        "github_issues": snapshot,
        "integration": {
            "patch_files": len(patches),
            "patch_layers": len({p.split("/")[1] for p in patches}),
            "dropin_source_files": len(dropin),
            "stages_named_by_dropin_sources": sum(1 for st in stages if st["dropin"]["files_naming_a_module"]),
            "stages_not_named_by_dropin_sources": sorted(
                st["core"] for st in stages if not st["dropin"]["files_naming_a_module"]
            ),
            "issues_fixed": "not recomputable: no machine-readable list ties an issue to its fix",
            "upstream_test_suites": "not recomputable: no committed aggregate of the per-layer comparison reports",
        },
    }
    import extraction  # imported here: `extraction` itself imports this module

    realizations = extraction.build(root)
    files["ledger/extraction_realizations.json"] = realizations
    uses: Counter[str] = Counter()
    for r in realizations["realizations"]:
        for how, where in r.get("use", {}).items():
            uses[how] += len(where)
    summary["extraction_realizations"] = {
        "path": "ledger/extraction_realizations.json",
        "extraction_files": realizations["extraction_files"],
        "directives": realizations["directives"],
        "distinct": len(realizations["realizations"]),
        "verdicts": realizations["verdicts"],
        "not_accepted_by_use": dict(sorted(uses.items())),
        "findings": len(realizations["findings"]),
        "stages_with_findings": sorted({f["stage"] for f in realizations["findings"]}),
        "unsettled": len(realizations["unsettled"]),
        "libraries": {lib["name"]: lib["files"] for lib in realizations["libraries"]},
        "gate_problems": sum(len(v) for v in realizations["problems"].values()),
    }
    summary["companions"] = companion_reports(root)
    summary["replay"] = {"path": replayed["path"], "kinds": replayed["kinds"]}
    summary["liveness"] = {key: value for key, value in lived.items() if key != "by_stage"}
    import defects  # imported here: `defects` itself imports this module

    reported = defects.build(root, [s["dir"] for s in registry], replayed)
    files.update(reported["files"])
    files.update(reported["issue_classes"])
    summary["defects"] = {**reported["summary"], "by_stage": reported["by_stage"]}
    summary["hook_tables"] = {
        "path": hooked["source"],
        "totals": hooked["totals"],
        "documents": sorted({table["document"] for table in hooked["tables"]}),
        "stages_named": len(hooked["by_stage"]),
        "not_declared": hooked["not_declared"],
    }
    files["ledger/summary.json"] = summary
    return files


def stale_files(root: Path = REPO_ROOT) -> list[str]:
    """Ledger files whose committed content differs from a fresh build (or that should not exist)."""
    fresh = {path: dump_json(obj) for path, obj in build_all(root).items()}
    stale = [path for path, text in fresh.items() if not (root / path).exists() or read_text(root / path) != text]
    for rel in tracked_files(root, "ledger/stages/*.json", "ledger/defects/*.json"):
        if rel not in fresh:
            stale.append(rel)
    return sorted(stale)
