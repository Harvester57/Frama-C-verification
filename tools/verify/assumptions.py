"""Gate 3: Print Assumptions audit and theorem/lemma/LoC census."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from .config import StageConfig
from .coq_parse import extract_lemmas, extract_print_assumptions, extract_theorems, strip_coq_comments
from .hygiene import GateError

_RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
_NAME_PAT = re.compile(r"^([A-Za-z_][A-Za-z0-9_.']*)(\s*:.*)?$")
_ENDERS = ("File ", "Warning:", "Error:", "[", "(cd ", "Entering ", "Leaving ")


@dataclass(frozen=True)
class AssumptionsResult:
    """Outputs computed by Gate 3."""

    assumptions_checked: int
    closed_theorems: list[str]
    reals_theorems: list[str]
    reals_compcert_theorems: list[str]
    allowed_reals_axioms: list[str]
    upstream_compcert_parameters: list[str]
    file_max_class: dict[str, str]
    class_counts_by_file: dict[str, dict[str, int]]
    zero_compcert_parameters_core: bool
    zero_axioms_core: bool
    unexpected_axioms: list[dict[str, object]]
    theorems_by_file: dict[str, int]
    lemmas_by_file: dict[str, int]
    rocq_loc_by_file: dict[str, int]
    stripped_sources: dict[str, str]


def parse_print_assumptions_blocks(log_lines: list[str]) -> list[list[str]]:
    """Parse `Closed under the global context` and `Axioms:` blocks from dune output."""
    blocks: list[list[str]] = []
    i = 0
    n = len(log_lines)
    while i < n:
        line = log_lines[i]
        stripped = line.strip()
        if stripped == "Closed under the global context":
            blocks.append([])
            i += 1
        elif stripped == "Axioms:":
            axioms: list[str] = []
            i += 1
            while i < n:
                cur = log_lines[i]
                cur_s = cur.strip()
                if cur_s in ("Closed under the global context", "Axioms:"):
                    break
                if cur == "" or cur[0].isspace():
                    i += 1
                    continue
                if cur.startswith(_ENDERS):
                    break
                m = _NAME_PAT.match(cur)
                if not m:
                    raise GateError(
                        f"ERROR: unparsable line inside a Print Assumptions block (log line {i + 1}): {cur!r}"
                    )
                axioms.append(m.group(1))
                i += 1
            if not axioms:
                raise GateError(f"ERROR: empty Axioms block before log line {i + 1}")
            blocks.append(axioms)
        else:
            i += 1
    return blocks


def run_assumptions(cfg: StageConfig, rocq_dir: Path, build_log_text: str) -> AssumptionsResult:
    """Execute Gate 3 Print Assumptions audit."""
    a = cfg.assumptions
    stripped_sources: dict[str, str] = {}
    theorems_by_file: dict[str, int] = {}
    lemmas_by_file: dict[str, int] = {}
    rocq_loc_by_file: dict[str, int] = {}
    declared_theorems: list[str] = []

    for fname in cfg.rocq_files:
        raw = (rocq_dir / fname).read_text(encoding="utf-8")
        rocq_loc_by_file[fname] = len(raw.splitlines())
        clean = strip_coq_comments(raw)
        stripped_sources[fname] = clean

        thm_src = raw if a.count_theorems_unstripped else clean
        lem_src = raw if a.count_lemmas_unstripped else clean
        thms = extract_theorems(thm_src, include_corollary=a.include_corollary)
        lems = extract_lemmas(lem_src)
        theorems_by_file[fname] = len(thms)
        lemmas_by_file[fname] = len(lems)

        if fname in ("Extract.v", "ExtractDiff.v"):
            if a.forbid_theorems_in_extract and (thms or (fname == "ExtractDiff.v" and lems)):
                raise GateError(f"ERROR: {fname} must not state theorems")
            continue
        mod = fname[:-2]
        if a.audit_all_statements:
            all_stmts = re.findall(
                r"^\s*(?:Theorem|Corollary|Lemma|Proposition|Fact|Remark|Example)\s+([A-Za-z0-9_']+)",
                clean,
                re.M,
            )
            declared_theorems.extend(f"{mod}.{t}" for t in all_stmts)
        else:
            declared_theorems.extend(f"{mod}.{t}" for t in thms)

    extract_text = stripped_sources["Extract.v"]
    directives, total_pa = extract_print_assumptions(extract_text)
    if not directives:
        raise GateError("ERROR: No Print Assumptions directives found in Extract.v")
    if len(directives) != total_pa:
        raise GateError("ERROR: a Print Assumptions command of Extract.v is not in the audited one-per-line form")
    dups = sorted({d for d in directives if directives.count(d) > 1})
    if dups:
        raise GateError(f"ERROR: duplicate Print Assumptions directives: {dups}")

    if a.strict_directive_match:
        missing = sorted(set(declared_theorems) - set(directives))
        extra = sorted(set(directives) - set(declared_theorems))
        if missing or extra:
            lines = ["ERROR: Print Assumptions directives do not match the Theorem set:"]
            lines.extend(f"  missing directive: {t}" for t in missing)
            lines.extend(f"  directive without Theorem: {t}" for t in extra)
            raise GateError("\n".join(lines))

    log_lines = build_log_text.splitlines()
    blocks = parse_print_assumptions_blocks(log_lines)

    if len(blocks) != len(directives):
        raise GateError(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

    if a.mode == "closed_only":
        non_closed = [(thm, axs) for thm, axs in zip(directives, blocks, strict=True) if axs]
        if non_closed:
            raise GateError(f"ERROR: Detected non-empty axiom dependencies: {non_closed[:5]}")
        by_file: dict[str, dict[str, int]] = {}
        for thm in directives:
            mod = thm.split(".", 1)[0]
            by_file.setdefault(mod + ".v", {"closed": 0, "reals": 0, "reals_compcert": 0})["closed"] += 1
        return AssumptionsResult(
            assumptions_checked=len(directives),
            closed_theorems=list(directives),
            reals_theorems=[],
            reals_compcert_theorems=[],
            allowed_reals_axioms=sorted(a.allowed_reals_axioms),
            upstream_compcert_parameters=sorted(a.upstream_compcert_parameters),
            file_max_class={},
            class_counts_by_file=by_file,
            zero_compcert_parameters_core=True,
            zero_axioms_core=True,
            unexpected_axioms=[],
            theorems_by_file=theorems_by_file,
            lemmas_by_file=lemmas_by_file,
            rocq_loc_by_file=rocq_loc_by_file,
            stripped_sources=stripped_sources,
        )

    allowed_reals = set(a.allowed_reals_axioms)
    upstream_cc = set(a.upstream_compcert_parameters)
    file_max = dict(a.file_max_class)

    if file_max:
        for fname in cfg.rocq_files:
            if fname not in ("Extract.v", "ExtractDiff.v") and fname[:-2] not in file_max:
                raise GateError(f"ERROR: no assumption class declared for {fname}")

    classes: dict[str, list[str]] = {"closed": [], "reals": [], "reals_compcert": []}
    unexpected: list[dict[str, object]] = []
    violations: list[tuple[str, str, str, list[str]]] = []

    for thm, axioms in zip(directives, blocks, strict=True):
        axs = set(axioms)
        bad = sorted(axs - allowed_reals - upstream_cc)
        if bad:
            unexpected.append({"theorem": thm, "axioms": bad})
            continue
        if not axs:
            cls = "closed"
        elif axs & upstream_cc and a.mode != "two_class":
            cls = "reals_compcert"
        else:
            cls = "reals"
        classes[cls].append(thm)
        mod = thm.split(".", 1)[0]
        if file_max and mod in file_max:
            if _RANK[cls] > _RANK[file_max[mod]]:
                violations.append((thm, cls, file_max[mod], sorted(axs)))

    if unexpected:
        raise GateError("ERROR: Unexpected axioms detected:\n" + "\n".join(f"  {item}" for item in unexpected))
    if violations:
        raise GateError(
            "ERROR: Theorems depend on assumptions above the class allowed for their file:\n"
            + "\n".join(f"  {t}: class {c}, file allows at most {al}: {axs}" for t, c, al, axs in violations)
        )

    exempt_prefixes = tuple(f"{m}." for m in a.core_exempt_modules)
    core_cc_bad = [t for t in classes["reals_compcert"] if not t.startswith(exempt_prefixes)]
    core_any_bad = [t for t in (classes["reals"] + classes["reals_compcert"]) if not t.startswith(exempt_prefixes)]

    if a.core_check_mode == "all_axioms" and core_any_bad:
        raise GateError(f"ERROR: Core theorems depend on axioms outside exempt modules: {core_any_bad[:5]}")
    if a.core_check_mode == "compcert_only" and core_cc_bad:
        raise GateError(f"ERROR: Core theorems depend on CompCert parameters outside exempt modules: {core_cc_bad[:5]}")

    by_file = {}
    for cls, names in classes.items():
        for thm in names:
            mod = thm.split(".", 1)[0]
            by_file.setdefault(mod + ".v", {"closed": 0, "reals": 0, "reals_compcert": 0})[cls] += 1

    closed_list = sorted(classes["closed"]) if a.sort_assumption_lists else classes["closed"]
    reals_list = sorted(classes["reals"]) if a.sort_assumption_lists else classes["reals"]
    cc_list = sorted(classes["reals_compcert"]) if a.sort_assumption_lists else classes["reals_compcert"]

    return AssumptionsResult(
        assumptions_checked=len(directives),
        closed_theorems=closed_list,
        reals_theorems=reals_list,
        reals_compcert_theorems=cc_list,
        allowed_reals_axioms=sorted(allowed_reals),
        upstream_compcert_parameters=sorted(upstream_cc),
        file_max_class={f"{k}.v": v for k, v in file_max.items()},
        class_counts_by_file=by_file,
        zero_compcert_parameters_core=not core_cc_bad,
        zero_axioms_core=not core_any_bad,
        unexpected_axioms=[],
        theorems_by_file=theorems_by_file,
        lemmas_by_file=lemmas_by_file,
        rocq_loc_by_file=rocq_loc_by_file,
        stripped_sources=stripped_sources,
    )
