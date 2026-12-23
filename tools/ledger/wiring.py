"""What the static wiring audit found in the verified fork, reduced to the code the fork wrote.

`wiring_audit.ml` reads every typed tree of a fork build, upstream code included. This module keeps
what concerns hand-written code that the fork added or changed, and joins it with the fork's
manifest:

  * a source file is `extracted` (a manifest entry of kind `extracted_core`: never audited),
    `added` (absent from the upstream base commit), `patched` (present there and changed),
    `upstream` (unchanged) or `generated` (written by the build: a module alias, a lexer, a parser);
    a preprocessed file (`x.pp.ml`) counts as the file it was made from;
  * a rule that needs no core call (`identical_branches`, `constant_probe`, `dummy_identifier`)
    is kept only on a line the fork added, since upstream code has such lines of its own;
  * every other rule is about calls to extracted functions and is kept wherever it is. A site names
    the applications it is about (`applications`): the call itself, or every call inside a discarded
    expression or a rebound value. A function counts as "every call flagged" when each of its
    applications, identified by position, is named by a site of a rule under which the input or the
    result is not the program's.

The result is `ledger/wiring_audit.json`. It is produced on a machine that has the fork and the
image, and committed: the ledger build reads it and never runs the audit.
"""

from __future__ import annotations

import json
import re
import subprocess
import tomllib
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

MANIFEST = "verified/VERIFIED_MANIFEST.json"
REPORT = "ledger/wiring_audit.json"
ALLOWLIST = "ledger/wiring_allowlist.toml"
ALLOWLIST_RULES = ("option_payload_discarded",)
ALLOWLIST_REQUIRED_FIELDS = (
    "file",
    "inside",
    "callee",
    "rule",
    "causal_status",
    "causal_evidence",
    "justification",
    "approved_by",
    "date",
)

RULES = {
    "constant_arguments": "a call to an extracted function whose arguments are all closed constants",
    "unit_argument": "a call to an extracted function whose only argument is `()`",
    "synthetic_arguments": "a call whose arguments are all closed constants or made-up data such as "
    "`List.map (fun _ -> c) xs`",
    "partly_synthetic_arguments": "a call with one made-up argument next to a live one",
    "partly_constant_record": "a call given a record with constant fields next to live ones",
    "result_ignored": "`ignore (...)` or `... |> ignore` over an expression holding such a call",
    "result_discarded": "`let _ = ...` or `e1; e2` discarding an expression holding such a call",
    "result_unused": "`let x = <call> in body` where `body` never mentions `x`",
    "result_logged_only": "`let x = <call> in body` (or direct expression) where the result only flows to a "
    "logging or printing function",
    "hash_as_argument": "a call to an extracted function whose arguments directly or via local binding derive from a "
    "`*.hash` function",
    "option_payload_discarded": "`Option.is_some` / `Option.is_none` or a `match` discarding the structured payload "
    "of an `'a option` returned by an extracted function",
    "set_laundering": "a call whose result is prepended to its own input list and fed into a deduplicating set "
    "constructor such as `IntSet.of_list` or `List.fold_right IntSet.add`",
    "tautological_guard": "a `bool`-returning call to an extracted function whose structured record/ADT arguments "
    "are constructed solely from constants, empty lists, or branchless scalar wrappers",
    "identical_arms": "a `match` over such a call whose arms are all the same expression",
    "shadowed_binding": "a top-level value bound twice in one module, the later binding calling an extracted function",
    "identical_branches": "`if c then X else X` on a line the fork added",
    "constant_probe": "a function `unit -> bool` whose body is a closed constant, on a line the fork added",
    "dummy_identifier": "a value whose name contains `dummy`, on a line the fork added",
}
# Rules that may fire without a direct extracted-module application: kept on lines the fork added
# (or whenever they name an extracted application).
LINE_RULES = ("identical_branches", "constant_probe", "dummy_identifier", "set_laundering")
# Rules under which the result of the call, or its input, is not the program's data.
NOT_LIVE_RULES = (
    "constant_arguments",
    "unit_argument",
    "synthetic_arguments",
    "result_ignored",
    "result_discarded",
    "result_unused",
    "result_logged_only",
    "hash_as_argument",
    "option_payload_discarded",
    "set_laundering",
    "tautological_guard",
)

_HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")


def _git(fork: Path, *args: str) -> str:
    done = subprocess.run(
        ["git", "-C", str(fork), "-c", "core.quotepath=off", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if done.returncode != 0:
        raise SystemExit(f"git {' '.join(args[:3])} failed in {fork}: {done.stderr.strip()[:300]}")
    return done.stdout


def added_lines(diff: str) -> dict[str, set[int]]:
    """Per file of a `git diff -U0`, the line numbers (in the new file) of the lines it adds."""
    found: dict[str, set[int]] = {}
    current: set[int] | None = None
    for line in diff.split("\n"):
        if line.startswith("+++ "):
            name = line[4:].strip()
            current = found.setdefault(name[2:] if name.startswith("b/") else name, set())
        elif current is not None and (match := _HUNK.match(line)):
            start, count = int(match.group(1)), int(match.group(2) or "1")
            current.update(range(start, start + count))
    return found


def fork_changes(fork: Path, base: str) -> tuple[set[str], dict[str, set[int]]]:
    """Files of the upstream base, and the lines the working tree adds to those it changes."""
    upstream = {path for path in _git(fork, "ls-tree", "-r", "--name-only", "-z", base).split("\0") if path}
    status = _git(fork, "diff", "--name-status", "--no-renames", base, "--")
    changed = sorted(line.split("\t", 1)[1] for line in status.split("\n") if line.startswith("M\t"))
    changed = [path for path in changed if path.endswith((".ml", ".mli", ".mll", ".mly"))]
    lines: dict[str, set[int]] = {}
    for start in range(0, len(changed), 100):
        lines.update(added_lines(_git(fork, "diff", "-U0", "--no-renames", base, "--", *changed[start : start + 100])))
    return upstream, lines


def written(path: str) -> str:
    """The file a person wrote, for a source name of the build (`x.pp.ml` is `x.ml` after preprocessing)."""
    return path[: -len(".pp.ml")] + ".ml" if path.endswith(".pp.ml") else path


def validate_allowlist(path: Path) -> tuple[dict[tuple[str, str, str, str], dict[str, Any]], list[str]]:
    """Load and validate `ledger/wiring_allowlist.toml`.

    Returns `(entries_by_key, errors)` where each key is `(file, inside, callee, rule)`.
    """
    if not path.is_file():
        return {}, []
    try:
        raw = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return {}, [f"{path.as_posix()}: failed to parse TOML: {exc}"]
    entries = raw.get("allow", [])
    if not isinstance(entries, list):
        return {}, [f"{path.as_posix()}: `allow` must be an array of tables"]
    by_key: dict[tuple[str, str, str, str], dict[str, Any]] = {}
    errors: list[str] = []
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"{path.as_posix()}: allow[{idx}] must be a table")
            continue
        missing = [f for f in ALLOWLIST_REQUIRED_FIELDS if not str(entry.get(f, "")).strip()]
        if missing:
            errors.append(f"{path.as_posix()}: allow[{idx}] missing non-empty field(s): {', '.join(missing)}")
            continue
        rule = str(entry["rule"]).strip()
        if rule not in ALLOWLIST_RULES:
            errors.append(
                f"{path.as_posix()}: allow[{idx}] rule {rule!r} is not allowlist-eligible "
                f"(allowed: {', '.join(ALLOWLIST_RULES)})"
            )
            continue
        causal_status = str(entry["causal_status"]).strip()
        if causal_status != "CAUSAL":
            errors.append(
                f"{path.as_posix()}: allow[{idx}] causal_status must be 'CAUSAL', got {causal_status!r}"
            )
            continue
        key = (
            str(entry["file"]).strip(),
            str(entry["inside"]).strip(),
            str(entry["callee"]).strip(),
            rule,
        )
        if any("*" in part or "?" in part for part in key):
            errors.append(f"{path.as_posix()}: allow[{idx}] wildcards are forbidden in {key!r}")
            continue
        if key in by_key:
            errors.append(f"{path.as_posix()}: duplicate allowlist key {key!r}")
            continue
        by_key[key] = dict(entry)
    return by_key, errors


def _default_allowlist_path() -> Path:
    return Path(__file__).resolve().parents[2] / ALLOWLIST


def _allowlist_match(
    site: dict[str, Any], allowlist: dict[tuple[str, str, str, str], dict[str, Any]]
) -> dict[str, Any] | None:
    if not allowlist:
        return None
    rule = site["rule"]
    if rule not in ALLOWLIST_RULES:
        return None
    apps = site.get("applications", [])
    if len(apps) != 1:
        return None
    callee = apps[0]["callee"]
    key = (written(site["file"]), site["inside"], callee, rule)
    return allowlist.get(key)


def summarize(
    report: dict[str, Any],
    fork: Path,
    digest: str,
    image: str,
    *,
    allowlist_path: Path | None = None,
) -> dict[str, Any]:
    manifest = json.loads((fork / MANIFEST).read_text(encoding="utf-8"))
    base = manifest["upstream_base_commit"]
    extracted = {entry["path"] for entry in manifest["files"] if entry["kind"] == "extracted_core"}
    kinds = {entry["path"]: entry["kind"] for entry in manifest["files"]}
    upstream, changed = fork_changes(fork, base)

    resolved_allowlist = _default_allowlist_path() if allowlist_path is None else allowlist_path
    allowlist, allow_errors = validate_allowlist(resolved_allowlist)
    if allow_errors:
        raise SystemExit("invalid wiring allowlist:\n" + "\n".join(f"  - {err}" for err in allow_errors))

    def origin(path: str) -> str:
        path = written(path)
        if path in extracted:
            return "extracted"
        if path not in upstream:
            # The upstream base has no such file: all of it is the fork's, unless the build wrote it.
            return "added" if (fork / path).is_file() else "generated"
        return "patched" if path in changed else "upstream"

    sites = []
    allowlisted_sites = []
    for site in report["sites"]:
        where = origin(site["file"])
        if where == "extracted":
            continue
        on_fork_line = where == "added" or (where == "patched" and site["line"] in changed[site["file"]])
        if site["rule"] in LINE_RULES and not on_fork_line and not site["applications"]:
            continue
        enriched = {**site, "origin": where, "on_a_line_the_fork_added": on_fork_line}
        matched = _allowlist_match(enriched, allowlist)
        if matched is not None:
            allowlisted_sites.append(
                {
                    **enriched,
                    "allowlist_justification": matched["justification"],
                    "allowlist_causal_status": matched["causal_status"],
                    "allowlist_approved_by": matched["approved_by"],
                    "allowlist_date": matched["date"],
                }
            )
            continue
        sites.append(enriched)
    values = [
        {**value, "origin": origin(value["file"])}
        for value in report["values_calling_a_core"]
        if origin(value["file"]) != "extracted"
    ]
    described = {(value["file"], value["value"]): value for value in values}
    flagged: dict[str, Counter[str]] = {}
    not_live: dict[str, set[tuple[str, int, int]]] = {}
    for site in sites:
        for application in site["applications"]:
            flagged.setdefault(application["callee"], Counter())[site["rule"]] += 1
            if site["rule"] in NOT_LIVE_RULES:
                position = (site["file"], application["line"], application["column"])
                not_live.setdefault(application["callee"], set()).add(position)
    functions: dict[str, dict[str, Any]] = {}
    for call in report["core_calls"]:
        if origin(call["file"]) == "extracted":
            continue  # one extracted module naming another: not hand-written code
        entry = functions.setdefault(call["callee"], {"call_sites": 0, "references": 0, "callers": []})
        entry["call_sites"] += call["sites"]
        entry["references"] += call["references"]
        value = described.get((call["file"], call["inside"]), {})
        entry["callers"].append(
            {
                "file": call["file"],
                "value": call["inside"],
                "sites": call["sites"],
                "references": call["references"],
                # Where the results of the calling value come from; absent when it only passes the function on.
                **({"results_core": value["results_core"], "results_native": value["results_native"]} if value else {}),
            }
        )
    by_function = []
    for callee, entry in sorted(functions.items()):
        rules = dict(sorted(flagged.get(callee, {}).items()))
        dead = len(not_live.get(callee, ()))
        callers = sorted(entry["callers"], key=lambda c: (c["file"], c["value"]))
        by_function.append(
            {
                "callee": callee,
                "module": callee.rsplit(".", 1)[0].rsplit(".", 1)[-1],
                "function": callee.rsplit(".", 1)[-1],
                "call_sites": entry["call_sites"],
                "references": entry["references"],
                "callers": callers,
                # Applications named by a site of each rule.
                "flagged": rules,
                # Applications named by a site of a rule under which the input or the result is not the program's.
                "not_live_applications": dead,
                "every_site_flagged_not_live": 0 < entry["call_sites"] <= dead,
                "callers_with_a_native_result": sum(1 for c in callers if c.get("results_native", 0) > 0),
            }
        )
    audited = sorted({written(path) for path in report["sources"] if origin(path) not in ("extracted", "generated")})
    per_rule = Counter(site["rule"] for site in sites)
    thin = [v for v in values if v["results_core"] and not v["results_native"]]
    return {
        "schema": 1,
        "manifest_digest": digest,
        "upstream_base_commit": base,
        "image": image,
        "taken_on": datetime.now(UTC).strftime("%Y-%m-%d"),
        "method": "typed trees (.cmt) of a dune build of the fork, read by tools/ledger/wiring_audit.ml; "
        "module aliases, `open` and local modules are resolved by the type checker. The audit is static: "
        "a call it accepts may never run.",
        "rules": RULES,
        "inputs": {
            "typed_trees_read": report["implementations_read"],
            "unreadable": report["unreadable"],
            "hand_written_sources": len(audited),
            "sources_by_origin": dict(sorted(Counter(origin(path) for path in audited).items())),
            "manifest_files_by_kind": dict(sorted(Counter(kinds.values()).items())),
        },
        "totals": {
            "extracted_values_named": len(by_function),
            "extracted_functions_applied": sum(1 for entry in by_function if entry["call_sites"]),
            "call_sites": sum(entry["call_sites"] for entry in by_function),
            "references": sum(entry["references"] for entry in by_function),
            "flagged_sites": len(sites),
            "allowlisted_sites": len(allowlisted_sites),
            "flagged_sites_by_rule": {rule: per_rule.get(rule, 0) for rule in RULES},
            "functions_with_a_flagged_site": sum(1 for entry in by_function if entry["flagged"]),
            "functions_with_every_site_flagged_not_live": sum(
                1 for entry in by_function if entry["every_site_flagged_not_live"]
            ),
            "values_calling_an_extracted_function": len(values),
            "values_returning_only_core_results": len(thin),
            "values_with_a_native_result": sum(1 for v in values if v["results_native"]),
        },
        "functions": by_function,
        "sites": sorted(sites, key=lambda s: (s["file"], s["line"], s["rule"], s["inside"])),
        "allowlisted_sites": sorted(
            allowlisted_sites, key=lambda s: (s["file"], s["line"], s["rule"], s["inside"])
        ),
        "values_calling_a_core": sorted(values, key=lambda v: (v["file"], v["line"], v["value"])),
    }
