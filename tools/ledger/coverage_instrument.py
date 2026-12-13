#!/usr/bin/env python3
"""Count the calls that cross the interface of every extracted core of the verified fork.

    python3 coverage_instrument.py digest  --root TREE     # print the manifest content digest
    python3 coverage_instrument.py apply   --root TREE     # rewrite the core directories in place
    python3 coverage_instrument.py collect --root TREE --digest D --suite NAME=DIR ... --out live_coverage.json

`coverage_run.py` runs the three commands inside a container, on a copy of a checkout of
`frama-c-verified`; nothing here touches the checkout. `apply` is meant for such a throw-away copy:
it changes the files that the fork's `sync_from_verification.py` copies from this repository, so the
result must never be committed (the fork's `audit_manifest.py` fails on it by design). Take the
digest, and run the manifest audit, before it.
For each extracted module `m` listed in `verified/VERIFIED_MANIFEST.json` whose directory dune builds, it

  * renames `m.ml` / `m.mli` to `m_uninstrumented.ml` / `m_uninstrumented.mli`,
  * writes a new `m.ml` that includes the renamed module and redefines every function declared at
    the top level of `m.mli`, so that a call first counts itself and then calls the extracted function, and
  * keeps `m.mli` unchanged, so the rest of the tree compiles against the same interface.

What is counted, and what is not:

  * A call is counted when hand-written code (or another extracted module) applies the function
    through the interface. Calls made inside the extracted module itself go to the renamed
    module and are not counted: the figure answers "is this function called from outside its
    module", not "did this code run". A function reached only through another function of its
    module reads zero.
  * A value that is not a function (no arrow in its declared type) cannot be called; it is listed
    with kind "value" and no count.
  * The call is counted once all the arguments of the declared type have been supplied. An
    abbreviation of the interface that stands for a function type in result position is expanded;
    any other hidden arrow leaves the count at the shorter arity.
  * Values declared inside a nested module (the standard-library and CompCert integer modules
    that Rocq extracts next to a core) are not wrapped and are not listed.
  * "distinct inputs" counts distinct `Hashtbl.hash_param 30 200` values of the argument tuple.
    A process stops hashing a function's arguments once it has seen `CAP` distinct values for it;
    a functional argument hashes by its closure. A count of 1 means every hashed call had the
    same argument hash.
  * A directory with no dune file is built by its own script, so `apply` leaves it alone. The ones in
    `TOOLS` are wrapped by `apply --only DIRECTORY` in a run of their own (`coverage_certc.py` for
    `verified/fc_certc`), and their functions count as instrumented only when `collect` is given a
    suite named after them. Any other such directory is listed with `"instrumented": false`.

Each process writes its counts when it exits, one file per core library, into the directory named by
the environment variable `FC_VERIFIED_COVERAGE_DIR`; without that variable nothing is written. A
process killed by a signal writes nothing. Every file starts with the executable, working directory
and command line of its process, and `collect` sorts processes into five kinds from that line:

  * `analysis_default`: a `frama-c` process given at least one C source (or a saved analysis,
    `-load file`), no OCaml code through `-load-module`, `-load-script` or `-load-library`, and no
    `verified-*` Eva domain. Only the three `analysis_*` kinds count as Frama-C running on a program.
    The build-tree binary that the test suites run under the name `frama-c` is such a process.
  * `analysis_verified_domain`: the same, with `-eva-domains` naming at least one `verified-*`
    domain: an analysis that opts in to a verified domain.
  * `analysis_test_module`: a `frama-c` process given a C source that loads OCaml code, all of it
    from the test directories of upstream Frama-C (`tests/`, `plugins/*/tests/`), and names no
    `verified-*` domain. Such a module drives Frama-C on the test's program. The kind exists only
    when no source file of those directories names an extracted module or library, which `collect`
    checks and records; otherwise these processes are `loaded_code`.
  * `loaded_code`: any other `frama-c` process that loads OCaml code (a `.cmxs`, `.ml`, ... file;
    naming a plug-in is not loading code) from the command line. A probe that calls an extracted
    function directly is such a process; its calls are kept in a separate column.
  * `other`: any other executable, or a `frama-c` process without a C source.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import posixpath
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

MANIFEST = "verified/VERIFIED_MANIFEST.json"
SUFFIX = "_uninstrumented"
CAP = 64
ENV = "FC_VERIFIED_COVERAGE_DIR"
KINDS = ("analysis_default", "analysis_verified_domain", "analysis_test_module", "loaded_code", "other")
ANALYSES = KINDS[:3]
# Directories of extracted code that the fork does not build with dune: the name their counts are
# written under, which is also the name of the suite that measures them.
TOOLS = {"verified/fc_certc": "fc_certc"}
LOADERS = ("-load-module", "-load-script", "-load-library")
CODE_SUFFIXES = (".cmxs", ".cmxa", ".cma", ".cmo", ".ml")
SEPARATOR = "\x1f"

RUNTIME = """\
(* Generated by coverage_instrument.py (Frama-C-Verification, tools/ledger) for an audit build. Never committed. *)
let cap = %(cap)d

type entry = { m : string; f : string; mutable hits : int; mutable hashes : int list; mutable n : int }

let entries : entry list ref = ref []

let register (m : string) (f : string) : entry =
  let e = { m; f; hits = 0; hashes = []; n = 0 } in
  entries := e :: !entries;
  e

let count (e : entry) : unit = e.hits <- e.hits + 1

(* False once [cap] distinct argument hashes are known: the caller then skips the hashing. *)
let wants (e : entry) : bool = e.n < cap

let note (e : entry) (h : int) : unit =
  if not (List.mem h e.hashes) then begin
    e.hashes <- h :: e.hashes;
    e.n <- e.n + 1
  end

let clean (s : string) : string =
  String.map (fun c -> if c = '\\t' || c = '\\n' || c = '\\r' || c = '\\031' then ' ' else c) s

let () =
  at_exit (fun () ->
      match Sys.getenv_opt "%(env)s" with
      | None | Some "" -> ()
      | Some dir -> (
          let called = List.filter (fun e -> e.hits > 0) !entries in
          if called <> [] then
            try
              let _, oc = Filename.open_temp_file ~temp_dir:dir "cov_" ".txt" in
              let cwd = try Sys.getcwd () with _ -> "" in
              output_string oc
                (Printf.sprintf "#process\\t%%s\\t%%s\\t%%s\\n" (clean Sys.executable_name) (clean cwd)
                   (String.concat "\\031" (List.map clean (Array.to_list Sys.argv))));
              List.iter
                (fun e ->
                  output_string oc
                    (Printf.sprintf "%(lib)s\\t%%s\\t%%s\\t%%d\\t%%s\\n" e.m e.f e.hits
                       (String.concat "," (List.map string_of_int e.hashes))))
                called;
              close_out oc
            with _ -> ()))
"""


def _strip_comments(src: str) -> str:
    """OCaml text with comments blanked (nesting respected), strings left alone."""
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if src.startswith("(*", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and src.startswith("*)", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


_ITEM = re.compile(r"(?m)^(val|type|module|and|exception|open|include|class|external)\b")
_VAL = re.compile(r"val\s+([a-z_][\w']*)\s*:\s*(.*)", re.S)


def _split_arrows(type_text: str) -> list[str]:
    """The parts of a type expression between its arrows at parenthesis depth 0."""
    parts, depth, last, i = [], 0, 0, 0
    while i < len(type_text):
        ch = type_text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and type_text.startswith("->", i):
            parts.append(type_text[last:i])
            last = i + 2
            i += 1
        i += 1
    parts.append(type_text[last:])
    return parts


_ABBREVIATION = re.compile(
    r"(?m)^(?:type|and)\s+(?:\([^)]*\)\s*|'\w+\s+)?([a-z_][\w']*)\s*=\s*([^|{]*?)\s*(?=^\S|\Z)", re.S
)
_RESULT_NAME = re.compile(r"^(?:\([^()]*\)\s*|'\w+\s+|[\w.']+\s+)*([a-z_][\w']*)$")


def abbreviations(text: str) -> dict[str, str]:
    """Type abbreviations of an interface whose right-hand side is a function type."""
    found = {}
    for match in _ABBREVIATION.finditer(text):
        body = match.group(2).strip()
        if body and len(_split_arrows(body)) > 1:
            found[match.group(1)] = body
    return found


def arity(type_text: str, known: dict[str, str] | None = None, depth: int = 0) -> int:
    """Arguments of a declared type: its arrows at depth 0, plus those of an abbreviated result type."""
    parts = _split_arrows(type_text)
    count = len(parts) - 1
    result = _RESULT_NAME.match(parts[-1].strip())
    if known and result and result.group(1) in known and depth < 8:
        count += arity(known[result.group(1)], known, depth + 1)
    return count


def top_level_values(mli: str) -> list[tuple[str, int]]:
    """(name, arity) of every `val` declared at column 0 of an interface, in order."""
    text = _strip_comments(mli)
    known = abbreviations(text)
    starts = [m.start() for m in _ITEM.finditer(text)]
    values: list[tuple[str, int]] = []
    for pos, start in enumerate(starts):
        end = starts[pos + 1] if pos + 1 < len(starts) else len(text)
        item = text[start:end]
        if not item.startswith("val"):
            continue
        # An item that follows a nested module stops at that module's closing `end`.
        item = re.split(r"(?m)^end\b", item)[0]
        match = _VAL.match(item)
        if not match:
            raise SystemExit(f"coverage: cannot read the declaration {item[:60]!r}")
        values.append((match.group(1), arity(match.group(2), known)))
    return values


def nested_values(mli: str) -> int:
    """How many `val` declarations of an interface sit inside a nested module.

    The wrapper lists top-level values only, so these have no entry in a report: the count says
    how much of an interface a report leaves out.
    """
    return len(re.findall(r"(?m)^[ \t]+val\s", _strip_comments(mli)))


def library_name(directory: Path) -> str:
    dune = directory / "dune"
    if dune.exists():
        match = re.search(r"\(library\s*\(name\s+(\w+)\)", dune.read_text(encoding="utf-8"))
        if match:
            return match.group(1)
    return ""


def extracted_modules(root: Path) -> list[dict[str, str]]:
    """One record per extracted module of the manifest: directory, library, module, stage, core."""
    manifest = json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    out = []
    for entry in manifest["files"]:
        if entry["kind"] != "extracted_core" or not entry["path"].endswith(".mli"):
            continue
        path = Path(entry["path"])
        out.append(
            {
                "directory": path.parent.as_posix(),
                "library": library_name(root / path.parent) or TOOLS.get(path.parent.as_posix(), ""),
                "module": path.stem,
                "stage": entry.get("stage", ""),
                "core": entry.get("core", ""),
                "sha256_mli": entry["sha256"],
            }
        )
    return sorted(out, key=lambda m: (m["directory"], m["module"]))


def module_digests(root: Path) -> list[dict[str, str]]:
    """The extracted modules of the manifest with the recorded SHA-256 of their `.ml` and `.mli`."""
    manifest = json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    found: dict[tuple[str, str], dict[str, str]] = {}
    for entry in manifest["files"]:
        if entry["kind"] != "extracted_core":
            continue
        path = Path(entry["path"])
        record = found.setdefault(
            (path.parent.as_posix(), path.stem),
            {
                "directory": path.parent.as_posix(),
                "module": path.stem,
                "stage": entry.get("stage", ""),
                "core": entry.get("core", ""),
                "source": "",
            },
        )
        record["sha256_" + path.suffix[1:]] = entry["sha256"]
        if path.suffix == ".ml":
            record["source"] = entry.get("source", "")
    return [found[key] for key in sorted(found)]


def manifest_digest(root: Path) -> str:
    """SHA-256 over the (path, sha256) pairs of the manifest's files and of the patched upstream files.

    It names the content of the extracted cores, shims, adapters and patched files that the fork
    was built from, and does not change when either repository gains an unrelated commit.
    """
    manifest = json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    digest = hashlib.sha256()
    for entry in sorted(manifest["files"], key=lambda e: e["path"]):
        digest.update(f"{entry['path']}\0{entry['sha256']}\n".encode())
    for layer in sorted(manifest.get("patched_upstream_files", {})):
        for path in sorted(manifest["patched_upstream_files"][layer]):
            content = (root / path).read_bytes().replace(b"\r\n", b"\n")
            digest.update(f"{layer}\0{path}\0{hashlib.sha256(content).hexdigest()}\n".encode())
    return digest.hexdigest()


def _module_name(file_stem: str) -> str:
    return file_stem[0].upper() + file_stem[1:]


def wrapper(module: str, values: list[tuple[str, int]], runtime: str) -> str:
    impl = _module_name(module + SUFFIX)
    lines = [
        "(* Generated by coverage_instrument.py (Frama-C-Verification, tools/ledger) for an audit build. Never committed. *)",
        f"include {impl}",
        "",
    ]
    for index, (name, count) in enumerate(values):
        if count == 0:
            continue
        args = [f"a{i}" for i in range(1, count + 1)]
        tuple_ = args[0] if count == 1 else "(" + ", ".join(args) + ")"
        entry = f"cov_entry_{index}"
        lines.append(
            f'let {entry} = {runtime}.register "{module}" "{name}"\n'
            f"let {name} {' '.join(args)} =\n"
            f"  {runtime}.count {entry};\n"
            f"  if {runtime}.wants {entry} then {runtime}.note {entry} (Hashtbl.hash_param 30 200 {tuple_});\n"
            f"  {impl}.{name} {' '.join(args)}\n"
        )
    return "\n".join(lines) + "\n"


def apply(root: Path, only: str = "") -> int:
    """Wrap the modules of every dune library, or with `only` the modules of one directory of `TOOLS`."""
    if only and only not in TOOLS:
        raise SystemExit(f"coverage: --only takes a directory of TOOLS, not {only}")
    modules = extracted_modules(root)
    by_directory: dict[str, list[dict[str, str]]] = defaultdict(list)
    for module in modules:
        if not only or module["directory"] == only:
            by_directory[module["directory"]].append(module)
    if only and not by_directory:
        raise SystemExit(f"coverage: the manifest lists no extracted module in {only}")
    wrapped = skipped = 0
    for directory, members in sorted(by_directory.items()):
        library = members[0]["library"]
        dune = root / directory / "dune"
        if not library or (directory in TOOLS and not only):
            skipped += len(members)
            why = "is built by its own script (apply --only)" if directory in TOOLS else "has no dune library"
            print(f"coverage: {directory} {why}; not instrumented")
            continue
        if directory not in TOOLS and "(modules" in dune.read_text(encoding="utf-8"):
            raise SystemExit(f"coverage: {directory}/dune lists its modules; add the generated ones by hand")
        runtime = f"verified_cov_rt_{library}"
        (root / directory / f"{runtime}.ml").write_text(
            RUNTIME % {"cap": CAP, "env": ENV, "lib": library}, encoding="utf-8", newline="\n"
        )
        for member in members:
            ml = root / directory / f"{member['module']}.ml"
            mli = root / directory / f"{member['module']}.mli"
            if (root / directory / f"{member['module']}{SUFFIX}.ml").exists():
                raise SystemExit(f"coverage: {directory}/{member['module']} is already instrumented")
            interface = mli.read_text(encoding="utf-8")
            values = top_level_values(interface)
            ml.rename(root / directory / f"{member['module']}{SUFFIX}.ml")
            (root / directory / f"{member['module']}{SUFFIX}.mli").write_text(interface, encoding="utf-8", newline="\n")
            ml.write_text(wrapper(member["module"], values, _module_name(runtime)), encoding="utf-8", newline="\n")
            wrapped += sum(1 for _, count in values if count)
    built = len(by_directory) - sum(
        1 for d, members in by_directory.items() if not members[0]["library"] or (d in TOOLS and not only)
    )
    listed = sum(len(members) for members in by_directory.values())
    print(
        f"coverage: wrapped {wrapped} functions of {listed - skipped} modules in {built} directories; "
        f"{skipped} modules of {len(by_directory) - built} directories not instrumented"
    )
    return 0


def _option_values(argv: list[str], names: tuple[str, ...]) -> list[str]:
    """Values given to some options, written `-opt value` or `-opt=value`."""
    values = []
    for index, arg in enumerate(argv):
        if arg in names and index + 1 < len(argv):
            values.append(argv[index + 1])
        elif arg.startswith(tuple(name + "=" for name in names)):
            values.append(arg.split("=", 1)[1])
    return values


def upstream_test_directories(root: Path) -> list[Path]:
    """The test directories that the fork inherits from upstream Frama-C (its own are under `verified/`)."""
    found = [root / "tests", *sorted(root.glob("plugins/*/tests")), *sorted(root.glob("src/plugins/*/tests"))]
    return [directory for directory in found if directory.is_dir()]


def upstream_tests_naming_extracted_code(root: Path) -> list[str]:
    """OCaml and dune files of the upstream test directories that name an extracted module or core library."""
    names = {module["module"] for module in extracted_modules(root)}
    names |= {module["library"] for module in extracted_modules(root) if module["library"]}
    pattern = re.compile("|".join(sorted(re.escape(name) for name in names)), re.IGNORECASE)
    naming = []
    for directory in upstream_test_directories(root):
        for path in sorted(directory.rglob("*")):
            if path.is_file() and (path.suffix in (".ml", ".mli") or path.name.startswith(("dune", "test_config"))):
                if pattern.search(path.read_text(encoding="utf-8", errors="replace")):
                    naming.append(path.relative_to(root).as_posix())
    return naming


def in_upstream_tests(cwd: str, loaded: str, tree: str) -> bool:
    """Whether a loaded file lies in a test directory of the tree at `tree`, outside `verified/`."""
    full = posixpath.normpath(posixpath.join(cwd, loaded))
    prefix = tree.rstrip("/") + "/"
    if not full.startswith(prefix):
        return False
    relative = full[len(prefix) :].removeprefix("_build/default/").split("/")
    return relative[0] != "verified" and "tests" in relative[:-1]


def process_kind(executable: str, argv: list[str], cwd: str = "", tree: str | None = None) -> str:
    """The kind of a process, from its command line (see the module text).

    `tree` is where the fork stood when the process ran, or None when a file of the upstream test
    directories names extracted code: a process that loads code is then never an analysis.
    """
    # The installed binary, the binary of the build tree (the test suites run it as `frama-c`), or a copy.
    if not (Path(executable).name in ("frama-c", "entry_point.exe") or Path(argv[0]).name == "frama-c"):
        return "other"
    has_source = any(arg.endswith((".c", ".i")) and not arg.startswith("-") for arg in argv[1:])
    has_program = has_source or bool(_option_values(argv, ("-load",)))  # `-load file`: a saved analysis
    verified_domain = any("verified-" in value for value in _option_values(argv, ("-eva-domains",)))
    # `-load-module eva,report` names plug-ins; `-load-module ../probe.cmxs` loads code.
    loaded = [part for value in _option_values(argv, LOADERS) for part in value.split(",")]
    code = [part for part in loaded if part.endswith(CODE_SUFFIXES)]
    if code:
        from_upstream_tests = tree is not None and all(in_upstream_tests(cwd, part, tree) for part in code)
        return "analysis_test_module" if from_upstream_tests and has_program and not verified_domain else "loaded_code"
    if not has_program:
        return "other"
    return "analysis_verified_domain" if verified_domain else "analysis_default"


def _read_counts(
    directory: Path, tree: str | None
) -> tuple[dict[tuple[str, str, str], dict[str, dict[str, Any]]], dict[str, Any]]:
    """Counts per (library, module, function) and process kind, and what the directory held."""
    counts: dict[tuple[str, str, str], dict[str, dict[str, Any]]] = {}
    files = 0
    unreadable = 0
    processes: dict[str, set[tuple[str, str, str]]] = {kind: set() for kind in KINDS}
    executables: dict[str, int] = defaultdict(int)
    for path in sorted(directory.rglob("cov_*.txt")):
        files += 1
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        if not lines or not lines[0].startswith("#process\t") or len(lines[0].split("\t")) != 4:
            unreadable += 1
            continue
        _, executable, cwd, command = lines[0].split("\t")
        argv = command.split(SEPARATOR)
        kind = process_kind(executable, argv, cwd, tree)
        # One process writes one file per core library: the same header names the same process.
        if (executable, cwd, command) not in processes[kind]:
            executables[Path(executable).name] += 1
        processes[kind].add((executable, cwd, command))
        for line in lines[1:]:
            parts = line.split("\t")
            if len(parts) != 5:
                unreadable += 1
                continue
            library, module, function, hits, hashes = parts
            entry = counts.setdefault((library, module, function), {}).setdefault(
                kind, {"calls": 0, "files": 0, "hashes": set(), "capped": False}
            )
            entry["calls"] += int(hits)
            entry["files"] += 1
            seen = [h for h in hashes.split(",") if h]
            entry["hashes"].update(seen)
            entry["capped"] = entry["capped"] or len(seen) >= CAP
    facts = {
        "files": files,
        "unreadable_files_or_lines": unreadable,
        # Distinct command lines: two runs of the same command in the same directory count once.
        "distinct_command_lines": {kind: len(found) for kind, found in processes.items()},
        "executables": dict(sorted(executables.items())),
    }
    return counts, facts


def collect(
    root: Path, suites: list[tuple[str, Path]], out: Path, digest: str, meta: dict[str, Any], recorded_root: str
) -> int:
    """Join the declared functions of every extracted interface with what the suites recorded.

    `recorded_root` is the path of the tree when the suites ran (the working directories in the
    count files start with it); `root` is where the same tree is read now.
    """
    naming = upstream_tests_naming_extracted_code(root)
    per_suite = {}
    suite_facts = {}
    for name, directory in suites:
        per_suite[name], suite_facts[name] = _read_counts(directory, None if naming else recorded_root)
    declared: list[dict[str, Any]] = []
    nested = 0
    for module in extracted_modules(root):
        mli = root / module["directory"] / f"{module['module']}.mli"
        nested += nested_values(mli.read_text(encoding="utf-8"))
        for name, count in top_level_values(mli.read_text(encoding="utf-8")):
            row: dict[str, Any] = {
                "library": module["library"],
                "directory": module["directory"],
                "module": module["module"],
                "stage": module["stage"],
                "core": module["core"],
                "function": name,
                "kind": "function" if count else "value",
                "arity": count,
                # A directory of TOOLS is measured only by the suite named after it.
                "instrumented": bool(module["library"])
                and bool(count)
                and (module["directory"] not in TOOLS or module["library"] in per_suite),
            }
            if row["instrumented"]:
                calls: dict[str, dict[str, int]] = {}
                hashes: dict[str, set[str]] = {kind: set() for kind in KINDS}
                capped = {kind: False for kind in KINDS}
                for suite, counts in per_suite.items():
                    for kind, entry in counts.get((module["library"], module["module"], name), {}).items():
                        calls.setdefault(kind, {})[suite] = entry["calls"]
                        hashes[kind] |= entry["hashes"]
                        capped[kind] = capped[kind] or entry["capped"]
                row["calls"] = {kind: dict(sorted(calls[kind].items())) for kind in KINDS if kind in calls}
                row["distinct_inputs"] = {kind: len(hashes[kind]) for kind in KINDS if kind in calls}
                # True when a process stopped hashing at the cap: the count is then a lower bound.
                row["distinct_inputs_lower_bound"] = {kind: capped[kind] for kind in KINDS if kind in calls}
            declared.append(row)
    known = {(r["library"], r["module"], r["function"]) for r in declared if r["instrumented"]}
    stray = sorted({key for counts in per_suite.values() for key in counts} - known)
    functions = [r for r in declared if r["kind"] == "function"]
    measured = [r for r in functions if r["instrumented"]]

    def called(*kinds: str) -> list[dict[str, Any]]:
        return [r for r in measured if any(kind in r["calls"] for kind in kinds)]

    def one_input(row: dict[str, Any]) -> bool:
        return max(row["distinct_inputs"].get(kind, 0) for kind in ANALYSES) == 1

    report = {
        "schema": 3,
        "manifest_digest": digest,
        **meta,
        "suites": suite_facts,
        # Empty: a process that loads only upstream test modules cannot be calling an extracted function itself.
        "upstream_test_files_naming_extracted_code": naming,
        "upstream_test_directories": len(upstream_test_directories(root)),
        "method": "calls across the interface of each extracted module, counted by generated wrappers "
        "(tools/ledger/coverage_instrument.py of Frama-C-Verification). Calls inside a module are not counted, "
        "values declared in nested modules are not listed, and a value that is not a function cannot be counted.",
        "process_kinds": {
            "analysis_default": "frama-c given a C source or a saved analysis, no OCaml code through -load-module, "
            "-load-script or -load-library, and no verified-* Eva domain",
            "analysis_verified_domain": "the same, with -eva-domains naming a verified-* domain",
            "analysis_test_module": "frama-c given a C source, loading OCaml code only from the test directories "
            "of upstream Frama-C, none of whose files names an extracted module, and no verified-* Eva domain",
            "loaded_code": "any other frama-c process loading OCaml code from the command line (a probe)",
            "other": "any other executable, or frama-c without a C source or a saved analysis",
        },
        "distinct_inputs_cap_per_process": CAP,
        "totals": {
            "modules": len({(r["library"], r["directory"], r["module"]) for r in declared}),
            "directories": len({r["directory"] for r in declared}),
            "directories_instrumented": len({r["directory"] for r in measured}),
            "functions": len(functions),
            "values": len(declared) - len(functions),
            # Declared inside a nested module: no wrapper, no entry below.
            "values_in_nested_modules": nested,
            "functions_not_instrumented": len(functions) - len(measured),
            "functions_called_in_an_analysis": len(called(*ANALYSES)),
            "functions_called_in_a_default_analysis": len(called("analysis_default")),
            "functions_called_only_with_a_verified_domain": sum(
                1
                for r in called("analysis_verified_domain")
                if not any(kind in r["calls"] for kind in ("analysis_default", "analysis_test_module"))
            ),
            "functions_called_in_an_analysis_only_with_a_test_module": sum(
                1
                for r in called("analysis_test_module")
                if not any(kind in r["calls"] for kind in ("analysis_default", "analysis_verified_domain"))
            ),
            "functions_called_in_an_analysis_with_one_input": sum(1 for r in called(*ANALYSES) if one_input(r)),
            "functions_called_only_by_loaded_code_or_other": sum(
                1 for r in measured if r["calls"] and not any(kind in r["calls"] for kind in ANALYSES)
            ),
            "functions_never_called": sum(1 for r in measured if not r["calls"]),
        },
        "modules": module_digests(root),
        "recorded_but_not_declared": [list(key) for key in stray],
        "functions": declared,
    }
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: report[k] for k in ("manifest_digest", "suites", "totals")}, indent=1))
    return 0 if not stray else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Call counting for the extracted cores (audit build only).")
    parser.add_argument("command", choices=("apply", "collect", "digest"))
    parser.add_argument("--root", type=Path, required=True, help="a tree of the fork (for apply: a copy)")
    parser.add_argument("--suite", action="append", default=[], help="NAME=DIRECTORY of recorded counts (collect)")
    parser.add_argument("--digest", default="", help="manifest digest taken before `apply` (collect)")
    parser.add_argument("--out", type=Path, default=Path("live_coverage.json"))
    parser.add_argument("--meta", action="append", default=[], help="KEY=VALUE copied into the report (collect)")
    parser.add_argument("--recorded-root", default="", help="path of the tree when the suites ran (default: --root)")
    parser.add_argument("--only", default="", help="apply: wrap only this directory of TOOLS")
    args = parser.parse_args()
    if args.command == "apply":
        return apply(args.root, args.only)
    if args.command == "digest":
        print(manifest_digest(args.root))
        return 0
    suites = [(s.split("=", 1)[0], Path(s.split("=", 1)[1])) for s in args.suite]
    if not suites:
        raise SystemExit("coverage: collect needs at least one --suite NAME=DIRECTORY")
    if not re.fullmatch(r"[0-9a-f]{64}", args.digest):
        raise SystemExit("coverage: collect needs --digest, the output of `digest` on the tree before `apply`")
    meta = dict(m.split("=", 1) for m in args.meta)
    recorded_root = args.recorded_root or args.root.resolve().as_posix()
    return collect(args.root, suites, args.out, args.digest, meta, recorded_root)


if __name__ == "__main__":
    sys.exit(main())
