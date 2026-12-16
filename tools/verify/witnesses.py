"""Gate 6a: Negative-witness catalogue audit and diff_report.json cross-check."""

from __future__ import annotations

import json
import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .assumptions import AssumptionsResult
from .config import StageConfig
from .coq_parse import extract_theorem_statement, extract_theorems
from .hygiene import GateError


@dataclass(frozen=True)
class WitnessesResult:
    """Outputs computed by Gate 6a."""

    negative_witnesses: Any
    negative_witness_classes: Any
    negative_witness_count: int
    negative_witness_ids_by_class: dict[str, list[str]]
    negative_witness_details: Any
    negative_witnesses_without_refutation: list[str]
    live_defect_count: int
    live_defect_ids: list[str]
    live_defects: list[dict[str, Any]]
    precondition_witnesses: dict[str, Any]
    design_trap_theorems: list[str]
    diff_report: dict[str, Any] | None
    notes: list[str]


def _resolve_diff_report(rocq_dir: Path, path_str: str, env_var: str) -> tuple[str, Path]:
    override = os.environ.get(env_var, "") if env_var else ""
    raw = override or path_str
    p = Path(raw)
    resolved = p if p.is_absolute() else (rocq_dir / p)
    return raw, resolved


def _load_diff_summary(
    mode: str,
    raw_path: str,
    diff_path: Path,
) -> tuple[dict[str, Any] | None, set[str], list[str], dict[str, Any]]:
    """Parse diff_report.json according to the stage's diff_report_mode."""
    notes: list[str] = []
    confirmed_live: set[str] = set()
    raw_diff: dict[str, Any] = {}

    if mode == "none":
        return None, confirmed_live, notes, raw_diff

    if not diff_path.is_file():
        if mode == "known_bugs_strict":
            notes.append("diff_report.json not yet generated")
            return None, confirmed_live, notes, raw_diff
        if mode in ("engine_style", "subdivided"):
            notes.append(f"differential report not found: {raw_path}")
            return {"status": "missing"}, confirmed_live, notes, raw_diff
        if mode == "domain_product":
            notes.append(f"differential report not found: {raw_path}")
            return {"present": False}, confirmed_live, notes, raw_diff
        notes.append(f"differential report not found: {raw_path}")
        return {"present": False, "path": raw_path}, confirmed_live, notes, raw_diff

    diff: dict[str, Any] = json.loads(diff_path.read_text(encoding="utf-8"))
    raw_diff = diff

    if mode == "live_defects":
        for item in diff.get("live_defects", []):
            if isinstance(item, dict) and item.get("id") and item.get("reproduced_live") is True:
                confirmed_live.add(str(item["id"]))
        return (
            {
                "present": True,
                "path": raw_path,
                "status": diff.get("status"),
                "confirmed_live_ids": sorted(confirmed_live),
            },
            confirmed_live,
            notes,
            raw_diff,
        )

    if mode == "known_bugs_strict":
        for b in diff.get("known_bugs", []):
            if isinstance(b, dict) and b.get("bug_id") and b.get("reproduced_live"):
                confirmed_live.add(str(b["bug_id"]))
        return None, confirmed_live, notes, raw_diff

    if mode == "domain_product":
        for item in diff.get("live_defects", []):
            if isinstance(item, dict) and item.get("id") and item.get("reproduced_live") is True:
                confirmed_live.add(str(item["id"]))
        return (
            {
                "present": True,
                "status": diff.get("status"),
                "oracle_programs": diff.get("oracle_programs"),
            },
            confirmed_live,
            notes,
            raw_diff,
        )

    if mode in ("part_d", "part_d_mthread", "eva_infra"):
        for item in diff.get("live_defects", []):
            if isinstance(item, dict) and item.get("id"):
                if any(k.startswith("reproduced") and v is True for k, v in item.items()):
                    confirmed_live.add(str(item["id"]))
        if mode == "part_d":
            part_d = diff.get("part_d_direct_ocaml")
            if isinstance(part_d, dict):
                for k, v in part_d.items():
                    if k in ("passed", "status"):
                        continue
                    if v is True or (isinstance(v, dict) and v.get("reproduced_live") is True):
                        confirmed_live.add(str(k))
        summary: dict[str, Any] = {
            "present": True,
            "path": raw_path,
            "status": diff.get("status"),
        }
        if mode == "eva_infra":
            pa = diff.get("part_a_oracle")
            if isinstance(pa, dict) and "lines" in pa:
                summary["oracle_lines"] = pa["lines"]
        elif mode == "part_d_mthread":
            if "oracle_scenarios" in diff:
                summary["oracle_scenarios"] = diff["oracle_scenarios"]
            elif "oracle_programs" in diff:
                summary["oracle_scenarios"] = diff["oracle_programs"]
        else:
            if "oracle_programs" in diff:
                summary["oracle_programs"] = diff["oracle_programs"]
        summary["confirmed_live_ids"] = sorted(confirmed_live)
        return summary, confirmed_live, notes, raw_diff

    if mode in ("engine_style", "subdivided"):
        kb_raw = diff.get("known_bugs", [])
        if isinstance(kb_raw, dict):
            kb_ids = sorted(str(k) for k in kb_raw)
        else:
            kb_ids = sorted(
                str(b.get("id") or b.get("bug_id"))
                for b in kb_raw
                if isinstance(b, dict) and (b.get("id") or b.get("bug_id"))
            )
        dp_raw = diff.get("documented_preconditions", [])
        if isinstance(dp_raw, dict):
            dp_ids = sorted(str(k) for k in dp_raw)
        else:
            dp_ids = sorted(
                str(p.get("id") or p.get("bug_id"))
                for p in dp_raw
                if isinstance(p, dict) and (p.get("id") or p.get("bug_id"))
            )
        confirmed_live.update(kb_ids)
        summary = {"status": diff.get("status")}
        if mode == "engine_style" and "frama_c_version" in diff:
            summary["frama_c_version"] = diff.get("frama_c_version")
        summary["known_bug_ids"] = kb_ids
        summary["documented_precondition_ids"] = dp_ids
        return summary, confirmed_live, notes, raw_diff

    if mode in ("multidim_full", "gauges_full"):
        kb = diff.get("known_bugs", [])
        kb_ids = sorted(
            str(b.get("id") or b.get("bug_id")) for b in kb if isinstance(b, dict) and (b.get("id") or b.get("bug_id"))
        )
        kb_live = sorted(
            str(b.get("id") or b.get("bug_id"))
            for b in kb
            if isinstance(b, dict) and (b.get("id") or b.get("bug_id")) and b.get("reproduced_live") is True
        )
        rc_ids = sorted(
            str(c.get("id") or c.get("bug_id"))
            for c in diff.get("rejected_candidates", [])
            if isinstance(c, dict) and (c.get("id") or c.get("bug_id"))
        )
        dp_ids = sorted(
            str(p.get("id") or p.get("bug_id"))
            for p in diff.get("documented_preconditions", [])
            if isinstance(p, dict) and (p.get("id") or p.get("bug_id"))
        )
        confirmed_live.update(kb_live)
        if mode == "multidim_full":
            sec_name, out_key, samp_key = "part_e_multidim_core", "multidim_core", "multidim_core_failure_samples"
        else:
            sec_name, out_key, samp_key = "part_e_gauges_core", "gauges_core", "gauges_core_failure_samples"
        part_e = diff.get(sec_name, {})
        core_summary: dict[str, Any] = {}
        if mode == "multidim_full":
            core_summary["section"] = sec_name
        core_summary.update(
            {
                "available": part_e.get("available"),
                "status": part_e.get("status"),
                "checks": part_e.get("checks"),
                "soundness_failures": part_e.get("soundness_failures"),
                "crashes": part_e.get("crashes"),
                "failure_samples": len(diff.get(samp_key, [])),
            }
        )
        return (
            {
                "present": True,
                "path": raw_path,
                "schema_version": diff.get("schema_version"),
                "status": diff.get("status"),
                "passed": diff.get("passed"),
                "frama_c_version": diff.get("frama_c_version"),
                "known_bug_ids": kb_ids,
                "known_bugs_reproduced_live": kb_live,
                "rejected_candidate_ids": rc_ids,
                "documented_precondition_ids": dp_ids,
                out_key: core_summary,
                "framac": diff.get("framac"),
                "top_level_keys": sorted(diff.keys()),
            },
            confirmed_live,
            notes,
            raw_diff,
        )

    raise GateError(f"ERROR: unknown diff_report_mode {mode!r}")


def _assign_owner(
    name: str,
    stems: list[str],
    refute_prefix: str,
    fixed_suffixes: tuple[str, ...],
) -> tuple[str, str] | None:
    best: tuple[str, str] | None = None
    for stem in stems:
        for kind, prefix, suffixes in (
            ("refutations", refute_prefix, ("",)),
            ("fixed_theorems", "fixed_", fixed_suffixes),
            ("companions", "companion_", ("",)),
        ):
            full = prefix + stem
            ok = any(name.endswith(sfx) and (name == full + sfx or name.startswith(full + "_")) for sfx in suffixes)
            if kind == "companions" and name == full:
                ok = False
            if ok and (best is None or len(stem) > len(best[0])):
                best = (stem, kind)
    return best


def run_witnesses(
    cfg: StageConfig,
    rocq_dir: Path,
    assumptions: AssumptionsResult,
) -> WitnessesResult:
    """Execute Gate 6a negative-witness verification and diff_report cross-check."""
    w = cfg.witnesses
    nw_path = rocq_dir / w.file
    nw_raw = nw_path.read_text(encoding="utf-8") if nw_path.is_file() else ""
    nw_text = assumptions.stripped_sources.get(w.file, nw_raw)
    nw_mod = w.file[:-2] if w.file.endswith(".v") else w.file
    nw_thms = extract_theorems(nw_text, include_corollary=cfg.assumptions.include_corollary)

    if w.require_no_compcert_params and nw_thms:
        allowed_nw = set(assumptions.closed_theorems) | set(assumptions.reals_theorems)
        bad_nw = [t for t in nw_thms if f"{nw_mod}.{t}" not in allowed_nw]
        if bad_nw:
            raise GateError(f"ERROR: {w.file} theorems depend on a CompCert parameter: {bad_nw}")

    raw_diff_path, diff_path = _resolve_diff_report(rocq_dir, w.diff_report_path, w.diff_report_env_var)
    diff_summary, confirmed_live, notes, raw_diff = _load_diff_summary(w.diff_report_mode, raw_diff_path, diff_path)

    if w.mode == "static_map":
        all_stage_thms: set[str] = set(nw_thms)
        for src in assumptions.stripped_sources.values():
            all_stage_thms.update(extract_theorems(src, include_corollary=cfg.assumptions.include_corollary))
        for thm_name in w.static_witnesses:
            if thm_name not in all_stage_thms:
                raise GateError(f"ERROR: expected negative witness theorem {thm_name} not found in stage .v files")
        for thm_name in w.precondition_witnesses:
            if thm_name not in all_stage_thms:
                raise GateError(f"ERROR: expected precondition witness {thm_name} not found in stage .v files")
        for thm_name in w.design_trap_theorems:
            if thm_name not in all_stage_thms:
                raise GateError(f"ERROR: expected design trap theorem {thm_name} not found in stage .v files")
        return WitnessesResult(
            negative_witnesses=dict(w.static_witnesses),
            negative_witness_classes=dict(w.classes),
            negative_witness_count=len(w.static_witnesses),
            negative_witness_ids_by_class={},
            negative_witness_details=w.static_details if w.static_details else None,
            negative_witnesses_without_refutation=[],
            live_defect_count=0,
            live_defect_ids=[],
            live_defects=[],
            precondition_witnesses=dict(w.precondition_witnesses),
            design_trap_theorems=list(w.design_trap_theorems),
            diff_report=diff_summary,
            notes=notes,
        )

    if w.mode == "apron_file":
        pat = w.witness_regex or r"WITNESS\s+stem=(\S+)\s+class=(\S+)\s+file=(\S+)\s+lines=(\S+)\s+diff=(\S+)"
        witnesses_list: list[dict[str, Any]] = []
        for m in re.finditer(pat, nw_raw):
            stem, cls, ufile, lines, diff_id = m.groups()
            if f"Theorem refute_{stem}" not in nw_raw and f"Theorem refute_buggy_{stem}" not in nw_raw:
                raise GateError(f"ERROR: Missing Theorem refute_{stem} in {w.file}")
            if f"Theorem fixed_{stem}_satisfies_spec" not in nw_raw:
                raise GateError(f"ERROR: Missing Theorem fixed_{stem}_satisfies_spec in {w.file}")
            witnesses_list.append({"stem": stem, "class": cls, "file": ufile, "lines": lines, "diff": diff_id})
        if diff_path.is_file():
            by_id = {b["bug_id"]: b for b in raw_diff.get("known_bugs", []) if isinstance(b, dict) and "bug_id" in b}
            for item in witnesses_list:
                if item["class"] == "bug":
                    entry = by_id.get(item["diff"])
                    if entry is None:
                        notes.append(f"diff_report missing bug_id {item['diff']}")
                    elif not entry.get("reproduced_live"):
                        raise GateError(f"ERROR: bug witness {item['diff']} not reproduced_live in diff_report.json")
        return WitnessesResult(
            negative_witnesses=witnesses_list,
            negative_witness_classes=dict(w.classes),
            negative_witness_count=len(witnesses_list),
            negative_witness_ids_by_class={},
            negative_witness_details=None,
            negative_witnesses_without_refutation=[],
            live_defect_count=0,
            live_defect_ids=[],
            live_defects=[],
            precondition_witnesses={},
            design_trap_theorems=[],
            diff_report=diff_summary,
            notes=notes,
        )

    if w.mode == "cil_clight":
        pat = w.witness_regex or r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s*$"
        entries = re.findall(pat, nw_raw, re.M)
        raw_lines = re.findall(r"^\s*WITNESS\b", nw_raw, re.M)
        if len(entries) != len(raw_lines):
            raise GateError(f"ERROR: malformed WITNESS line in {w.file}")
        witnesses_list = []
        for stem, cls in entries:
            ref_thm = f"refute_naive_{stem}"
            rej_thm = f"validator_rejects_{stem}"
            if ref_thm not in nw_thms or rej_thm not in nw_thms:
                raise GateError(f"ERROR: WITNESS {stem} missing {ref_thm} or {rej_thm} in {w.file}")
            witnesses_list.append(
                {
                    "id": f"{cls}_{stem}",
                    "stem": stem,
                    "classification": cls,
                    "refutation_theorem": f"{nw_mod}.{ref_thm}",
                    "rejection_theorem": f"{nw_mod}.{rej_thm}",
                }
            )
        return WitnessesResult(
            negative_witnesses=witnesses_list,
            negative_witness_classes=dict(w.classes),
            negative_witness_count=len(witnesses_list),
            negative_witness_ids_by_class={},
            negative_witness_details=None,
            negative_witnesses_without_refutation=[],
            live_defect_count=0,
            live_defect_ids=[],
            live_defects=[],
            precondition_witnesses={},
            design_trap_theorems=[],
            diff_report=None,
            notes=notes,
        )

    if w.mode in ("bug_diff", "bug_issue", "engine_style"):
        if w.mode == "bug_issue":
            pat = w.witness_regex or r"^\s*WITNESS\s+(bug_[A-Za-z0-9_]+)\s+issue=#(\d+)\s*$"
        else:
            pat = w.witness_regex or r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$"
        entries = re.findall(pat, nw_raw, re.M)
        nw_map: dict[str, str] = {}
        nw_details: dict[str, Any] = {}
        preconds: dict[str, Any] = dict(w.precondition_witnesses)
        traps: list[str] = list(w.design_trap_theorems)
        for wid, ref_val in entries:
            if wid.startswith("precond_"):
                preconds.setdefault(wid, "documented_precondition")
                continue
            if wid.startswith("trap_") or wid.startswith("design_"):
                if wid not in traps:
                    traps.append(wid)
                continue
            nw_map[wid] = "refuted"
            if w.mode == "bug_issue":
                nw_details[wid] = {"issue": int(ref_val)}
            else:
                nw_details[wid] = {"diff_id": ref_val}
        if w.static_witnesses:
            nw_map = dict(w.static_witnesses)
        nw_details_out: Any = dict(w.static_details) if w.static_details else nw_details
        return WitnessesResult(
            negative_witnesses=nw_map,
            negative_witness_classes=dict(w.classes),
            negative_witness_count=len(nw_map),
            negative_witness_ids_by_class={},
            negative_witness_details=nw_details_out,
            negative_witnesses_without_refutation=[],
            live_defect_count=0,
            live_defect_ids=[],
            live_defects=[],
            precondition_witnesses=preconds,
            design_trap_theorems=traps,
            diff_report=diff_summary,
            notes=notes,
        )

    if w.mode == "simple_tags":
        pat = w.witness_regex or r"^\s*WITNESS\s+stem=(\S+)\s+class=(\S+)\s+lines=(\S+)\s+diff=(\S+)\s*$"
        rows = re.findall(pat, nw_raw, re.M)
        raw_lines = re.findall(r"^\s*WITNESS\b", nw_raw, re.M)
        if len(rows) != len(raw_lines):
            raise GateError(f"ERROR: malformed WITNESS line in {w.file} (matched {len(rows)}/{len(raw_lines)})")
        witnesses_simple: list[dict[str, Any]] = []
        by_cls_simple: dict[str, list[str]] = {}
        for stem, cls, lines, diff_id in rows:
            refs = [t for t in nw_thms if t.startswith("refute_" + stem)]
            fixeds = [t for t in nw_thms if t.startswith("fixed_" + stem) and t.endswith("_satisfies_spec")]
            comps = [t for t in nw_thms if t.startswith("companion_" + stem + "_")]
            if not refs or not fixeds:
                raise GateError(f"ERROR: witness {stem} missing refute_* or fixed_*_satisfies_spec theorem")
            if not diff_path.is_file():
                live = "not_checked_no_diff_report"
            elif diff_id == "none":
                live = "no_diff_report_entry"
            elif diff_id in confirmed_live:
                live = "confirmed_live"
            else:
                live = "diff_id_not_found"
            wid = f"{cls}_{stem}"
            by_cls_simple.setdefault(cls, []).append(wid)
            witnesses_simple.append(
                {
                    "id": wid,
                    "stem": stem,
                    "classification": cls,
                    "upstream_lines": lines,
                    "diff_report_id": None if diff_id == "none" else diff_id,
                    "live_status": live,
                    "refutations": refs,
                    "fixed_theorems": fixeds,
                    "companions": comps,
                }
            )
        return WitnessesResult(
            negative_witnesses=witnesses_simple,
            negative_witness_classes=sorted(by_cls_simple.keys()),
            negative_witness_count=len(witnesses_simple),
            negative_witness_ids_by_class=by_cls_simple,
            negative_witness_details=None,
            negative_witnesses_without_refutation=[],
            live_defect_count=0,
            live_defect_ids=[],
            live_defects=[],
            precondition_witnesses={},
            design_trap_theorems=[],
            diff_report=diff_summary,
            notes=notes,
        )

    # Default: "witness_tags" (including gauges and multidim variants)
    if w.mode == "multidim":
        pat = (
            w.witness_regex
            or r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+file=([a-z0-9_]+\.ml)\s+lines=([0-9,-]+)\s+diff=([A-Za-z0-9_-]+)\s*$"
        )
    else:
        pat = w.witness_regex or r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=(\S+)\s+diff=(\S+)\s*$"

    entries_list = re.findall(pat, nw_raw, re.M)
    raw_witness_lines = re.findall(r"^\s*WITNESS\b", nw_raw, re.M)
    if len(entries_list) != len(raw_witness_lines):
        raise GateError(
            f"ERROR: malformed WITNESS line in {w.file} (matched {len(entries_list)}/{len(raw_witness_lines)})"
        )

    known_by_id: dict[str, dict[str, Any]] = {
        str(b.get("id") or b.get("bug_id")): b
        for b in (raw_diff.get("known_bugs", []) if isinstance(raw_diff.get("known_bugs"), list) else [])
        if isinstance(b, dict) and (b.get("id") or b.get("bug_id"))
    }
    rejected_by_id: dict[str, dict[str, Any]] = {
        str(b.get("id") or b.get("bug_id")): b
        for b in (
            raw_diff.get("rejected_candidates", []) if isinstance(raw_diff.get("rejected_candidates"), list) else []
        )
        if isinstance(b, dict) and (b.get("id") or b.get("bug_id"))
    }
    precond_by_id: dict[str, dict[str, Any]] = {
        str(b.get("id") or b.get("bug_id")): b
        for b in (
            raw_diff.get("documented_preconditions", [])
            if isinstance(raw_diff.get("documented_preconditions"), list)
            else []
        )
        if isinstance(b, dict) and (b.get("id") or b.get("bug_id"))
    }
    without_refutation: list[str] = []
    live_defects_out: list[dict[str, Any]] = []
    live_defect_ids: list[str] = []
    witnesses_out: list[dict[str, Any]] = []
    if entries_list:
        stems = [e[0] for e in entries_list]
        if len(set(stems)) != len(stems):
            raise GateError(f"ERROR: duplicate WITNESS stems in {w.file}: {stems}")
        for ent in entries_list:
            stem = ent[0]
            cls = ent[1]
            if cls not in w.classes:
                raise GateError(f"ERROR: WITNESS {stem}: unknown class {cls}")

        details: dict[str, dict[str, list[str]]] = {
            stem: {"refutations": [], "fixed_theorems": [], "companions": []} for stem in stems
        }
        for t in nw_thms:
            o = _assign_owner(t, stems, w.refute_prefix, w.fixed_suffixes)
            if o is None:
                raise GateError(f"ERROR: {w.file} theorem {t} belongs to no WITNESS entry")
            details[o[0]][o[1]].append(t)

        unbacked: list[str] = []
        for ent in entries_list:
            if w.mode == "multidim":
                stem, cls, ufile, lines, diff_id = ent
                ufile = w.upstream_dir + ufile
            else:
                stem, cls, lines, diff_id = ent
                ufile = w.default_upstream_file
            d = details[stem]
            if cls == "cand":
                if not (d["refutations"] or d["fixed_theorems"] or d["companions"]):
                    raise GateError(f"ERROR: {cls}_{stem} has no theorem")
            elif w.mode == "multidim" and not d["refutations"] and d["fixed_theorems"]:
                without_refutation.append(f"{cls}_{stem}")
            elif not d["refutations"] or not d["fixed_theorems"]:
                raise GateError(
                    f"ERROR: {cls}_{stem} needs at least one {w.refute_prefix}* and one fixed_*_satisfies_spec Theorem"
                )
            if w.check_refutation_negation:
                for t in d["refutations"]:
                    st = extract_theorem_statement(nw_text, t)
                    if st is None or not st.startswith("~"):
                        raise GateError(f"ERROR: {t} is not stated as the negation of a specification")
                for t in d["fixed_theorems"]:
                    st = extract_theorem_statement(nw_text, t)
                    if st is None or st.startswith("~"):
                        raise GateError(f"ERROR: {t} is stated as a negation")

            if not diff_path.is_file():
                live = "not_checked_no_diff_report"
            elif diff_id == "none":
                live = "no_diff_report_entry"
            elif diff_id.startswith("dropin_"):
                live = "confirmed_live_dropin"
            elif diff_id in confirmed_live:
                live = "confirmed_live"
            elif diff_id in rejected_by_id:
                live = "rejected_candidate_not_reached_live"
            elif diff_id in precond_by_id:
                live = "documented_precondition"
            else:
                live = "diff_id_not_found"

            if cls == "bug" and live not in ("confirmed_live", "confirmed_live_dropin"):
                unbacked.append(f"bug_{stem} (diff={diff_id}: {live})")

            if w.mode in ("multidim", "gauges"):
                cat = (
                    (known_by_id.get(diff_id) or {}).get("category")
                    or (rejected_by_id.get(diff_id) or {}).get("category")
                    or (precond_by_id.get(diff_id) or {}).get("category")
                )
                if cat is None and diff_id in rejected_by_id:
                    cat = "rejected"
                elif cat is None and diff_id in precond_by_id:
                    cat = "precondition"
                entry_dict: dict[str, Any] = {
                    "id": f"{cls}_{stem}",
                    "stem": stem,
                    "classification": cls,
                    "upstream_file": ufile,
                    "upstream_lines": lines,
                }
                if w.mode == "multidim":
                    entry_dict["has_refutation"] = bool(d["refutations"])
                entry_dict.update(
                    {
                        "diff_report_id": None if diff_id == "none" else diff_id,
                        "live_status": live,
                        "category": cat,
                        "refutations": d["refutations"],
                        "fixed_theorems": d["fixed_theorems"],
                        "companions": d["companions"],
                    }
                )
                witnesses_out.append(entry_dict)
            else:
                witnesses_out.append(
                    {
                        "id": f"{cls}_{stem}",
                        "stem": stem,
                        "classification": cls,
                        "upstream_lines": lines,
                        "diff_report_id": None if diff_id == "none" else diff_id,
                        "live_status": live,
                        "refutations": d["refutations"],
                        "fixed_theorems": d["fixed_theorems"],
                        "companions": d["companions"],
                    }
                )

        if w.mode == "multidim":
            live_entries = re.findall(
                r"^\s*LIVE\s+id=([A-Za-z0-9_-]+)\s+file=([a-z0-9_]+\.ml)\s+lines=([0-9,-]+)\s*$",
                nw_raw,
                re.M,
            )
            for bid, up_file, lines in live_entries:
                live_defect_ids.append(bid)
                live_s = (
                    "confirmed_live"
                    if bid in confirmed_live
                    else ("not_checked_no_diff_report" if not diff_path.is_file() else "diff_id_not_found")
                )
                live_defects_out.append(
                    {
                        "id": bid,
                        "upstream_file": w.upstream_dir + up_file,
                        "upstream_lines": lines,
                        "live_status": live_s,
                        "category": (known_by_id.get(bid) or {}).get("category"),
                    }
                )
            for w_ in without_refutation:
                notes.append(
                    f"{w_}: no refute_* theorem (the upstream behaviour is a failed assertion, "
                    "outside the total model); positive theorem and companion only"
                )

        for u in unbacked:
            notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")
        if w.fail_on_unbacked_bugs and unbacked and diff_path.is_file():
            raise GateError(f"ERROR: bug witness(es) not confirmed by diff_report.json: {unbacked}")
    else:
        if not nw_thms:
            raise GateError(f"ERROR: {w.file} has no Theorem declarations")
        refutes = [t for t in nw_thms if t.startswith("refute_")]
        fixeds = [t for t in nw_thms if t.startswith("fixed_")]
        if not refutes:
            raise GateError(f"ERROR: {w.file} has no refute_* theorems")
        for t in refutes:
            stem = t[len("refute_") :]
            witnesses_out.append(
                {
                    "id": t,
                    "stem": stem,
                    "classification": "bug",
                    "refutations": [t],
                    "fixed_theorems": [f for f in fixeds if f.startswith("fixed_" + stem)],
                    "companions": [],
                }
            )

    by_class = {c: sorted(item["id"] for item in witnesses_out if item["classification"] == c) for c in w.classes}
    return WitnessesResult(
        negative_witnesses=witnesses_out,
        negative_witness_classes=dict(w.classes),
        negative_witness_count=len(witnesses_out),
        negative_witness_ids_by_class=by_class,
        negative_witness_details=None,
        negative_witnesses_without_refutation=without_refutation,
        live_defect_count=len(live_defects_out),
        live_defect_ids=live_defect_ids,
        live_defects=live_defects_out,
        precondition_witnesses={},
        design_trap_theorems=[],
        diff_report=diff_summary,
        notes=notes,
    )
