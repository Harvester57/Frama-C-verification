"""Differential probe of the integer extraction realizations against Rocq.

For every `Extract [Inlined] Constant` directive that realizes a standard-library function over
`positive`, `N`, `Z` or `nat`, this computes the Rocq function on a fixed grid of inputs
(`Eval vm_compute`) and the OCaml realization on the same grid (compiled against the stage's
`zarith_shim.ml`), and records where the two differ.

It needs Docker and one of the Track B Rocq images. The container runs offline:

    python tools/ledger/realization_probe.py --image rte-rocq:local

writes `ledger/extraction_probe.json`. The host gates only read that file and check that it
covers the directives and shim contents now in the tree (problem `probe_missing` of `extraction.review`).

A grid is not a proof: "no difference" means no difference on the inputs listed in `GRID`.
"""

from __future__ import annotations

import argparse
import itertools
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

import extraction
from extraction import shim_hash, short_name
from ledgerlib import REPO_ROOT, dump_json, read_text, write_text

BIG = 2**70
GRID: dict[str, list[int]] = {
    "Z": [*range(-9, 10), BIG, -BIG],
    "z": list(range(-5, 10)),  # exponents, shift amounts, bit indices: kept small
    "P": [*range(1, 13), BIG],
    "p": list(range(1, 10)),
    "N": [*range(0, 13), BIG],
    "n": list(range(0, 8)),
    "c": [0, -1, 1],  # comparison: Eq, Lt, Gt
}
# Short name -> "argument kinds>result kinds". Kinds: Z, P (positive), N, n (nat), b (bool),
# c (comparison); z and p are Z and positive on the small grid. Two result kinds mean a pair.
SIGNATURES: dict[str, str] = {
    **{f"Nat.{f}": "nn>n" for f in ("add", "sub", "mul", "div", "modulo", "max", "min")},
    **{f"Nat.{f}": "nn>b" for f in ("ltb", "leb", "eqb")},
    **{f"Pos.{f}": "PP>P" for f in ("add", "sub", "mul", "lor", "gcd", "add_carry")},
    **{f"Pos.{f}": "P>P" for f in ("succ", "pred_double", "div2", "div2_up", "size")},
    **{f"Pos.{f}": "PP>N" for f in ("land", "lxor", "ldiff")},
    **{f"Pos.{f}": "PP>b" for f in ("eqb", "leb", "ltb")},
    "Pos.pred_N": "P>N",
    "Pos.size_nat": "P>n",
    "Pos.compare": "PP>c",
    "Pos.compare_cont": "cPP>c",
    "Pos.gcdn": "nPP>P",
    "Pos.Ndouble": "N>N",
    "Pos.Nsucc_double": "N>N",
    "Pos.of_succ_nat": "n>P",
    "Pos.iter": "Zp>Z",  # probed with the successor of Z as the iterated function
    **{f"N.{f}": "NN>N" for f in ("sub", "land", "lor", "lxor", "ldiff")},
    "N.compare": "NN>c",
    "N.leb": "NN>b",
    "N.double": "N>N",
    "N.succ_double": "N>N",
    "N.succ_pos": "N>P",
    "N.pos_div_eucl": "PN>NN",
    **{f"Z.{f}": "ZZ>Z" for f in ("add", "sub", "mul", "max", "min", "div", "modulo", "quot", "rem", "gcd", "lcm")},
    **{f"Z.{f}": "ZZ>Z" for f in ("land", "lor", "lxor")},
    **{f"Z.{f}": "Z>Z" for f in ("opp", "abs", "succ", "pred", "double", "succ_double", "pred_double", "lnot")},
    **{f"Z.{f}": "Z>Z" for f in ("log2", "div2")},
    **{f"Z.{f}": "ZZ>b" for f in ("eqb", "leb", "ltb", "geb", "gtb")},
    **{f"Z.{f}": "Zz>Z" for f in ("pow", "shiftl", "shiftr")},
    **{f"Z.{f}": "ZZ>ZZ" for f in ("quotrem", "div_eucl")},
    "Z.compare": "ZZ>c",
    "Z.abs_N": "Z>N",
    "Z.pos_div_eucl": "PZ>ZZ",
    "Z.pow_pos": "Zp>Z",
    "Z.even": "Z>b",
    "Z.odd": "Z>b",
    "Z.testbit": "Zz>b",
    "Z.ones": "z>Z",
    "Z.of_nat": "n>Z",
    "Z.to_nat": "z>n",
    "Z.to_pos": "Z>P",
    "Z.to_N": "Z>N",
    "Z.of_N": "N>Z",
    "Z.pos_sub": "PP>Z",
    "Z.sqrtrem": "Z>ZZ",
}
# A function argument supplied in front of the grid arguments: (Rocq term, OCaml term).
LEADING = {"Pos.iter": ("Z.succ", "Zarith_shim.z_succ")}

_ROCQ_LIST = {"Z": "zs", "z": "zsmall", "P": "ps", "p": "psmall", "N": "ns", "n": "nats", "c": "cs"}
_ROCQ_SCOPE = {"Z": "Z", "z": "Z", "P": "positive", "p": "positive", "N": "N", "n": "nat"}
_ROCQ_ENC = {
    "Z": "{x}",
    "P": "Zpos {x}",
    "N": "Z.of_N {x}",
    "n": "Z.of_nat {x}",
    "b": "(if {x} then 1 else 0)",
    "c": "(match {x} with Eq => 0 | Lt => -1 | Gt => 1 end)",
}
_OCAML_SHOW = {
    "Z": "Z.to_string",
    "P": "Z.to_string",
    "N": "Z.to_string",
    "n": "string_of_int",
    "b": "show_b",
    "c": "string_of_int",
}


def probe_cases(root: Path) -> list[dict[str, str]]:
    """Every (Rocq name, OCaml text, shim content) that the tree declares and the probe can run."""
    seen: dict[tuple[str, str, str], dict[str, str]] = {}
    for rel in extraction.extraction_files(root):
        shim = shim_hash(root, rel)
        if shim is None:
            continue
        for d in extraction.parse_directives(read_text(root / rel)):
            if d["kind"] != "Inductive" and short_name(d["name"]) in SIGNATURES:
                key = (d["name"], d["strings"][0], shim)
                seen.setdefault(key, {"rocq": key[0], "ocaml": key[1], "shim": shim, "shim_file": rel})
    return [seen[k] for k in sorted(seen)]


def _grid(sig: str) -> tuple[str, str]:
    args, res = sig.split(">")
    return args, res


def _rocq_literal(kind: str, v: int) -> str:
    if kind == "c":
        return {0: "Eq", -1: "Lt", 1: "Gt"}[v]
    return f"({v})%{_ROCQ_SCOPE[kind]}"


def rocq_source(names: list[str]) -> str:
    lines = [
        "From Stdlib Require Import ZArith NArith PArith Bool List.",
        "From Corelib Require Import BinNums PosDef NatDef IntDef.",
        "Import ListNotations.",
        "Local Open Scope Z_scope.",
    ]
    for kind, var in _ROCQ_LIST.items():
        typ = "comparison" if kind == "c" else _ROCQ_SCOPE[kind]
        items = "; ".join(_rocq_literal(kind, v) for v in GRID[kind])
        lines.append(f"Definition {var} : list {typ} := [{items}].")
    for name in names:
        args, res = _grid(SIGNATURES[short_name(name)])
        lead = LEADING.get(short_name(name), ("", ""))[0]
        call = " ".join([name, *([lead] if lead else []), *(f"a{i}" for i in range(len(args)))])
        if len(res) == 1:
            body = "[" + _ROCQ_ENC[res].format(x=f"({call})") + "]"
        else:
            body = (
                f"(let '(r0, r1) := {call} in [{_ROCQ_ENC[res[0]].format(x='r0')}; {_ROCQ_ENC[res[1]].format(x='r1')}])"
            )
        for i in reversed(range(len(args))):
            body = f"flat_map (fun a{i} => {body}) {_ROCQ_LIST[args[i]]}"
        lines.append(f"Eval vm_compute in ({body}).")
    return "\n".join(lines) + "\n"


def _ocaml_literal(kind: str, v: int) -> str:
    return f"({v})" if kind in "nc" else f'(Z.of_string "{v}")'


def ocaml_source(cases: list[tuple[str, str]]) -> str:
    """One program for the cases (signature key, OCaml text) of one shim."""
    lines = [
        'let show_b x = if x then "1" else "0"',
        "let exn e = \"!\" ^ String.map (fun ch -> if ch = ' ' then '_' else ch) (Printexc.to_string e)",
        "let case id cells = print_string id; List.iter (List.iter (fun t -> print_char ' '; print_string t)) cells; print_newline ()",
    ]
    for kind, var in _ROCQ_LIST.items():
        lines.append(f"let {var} = [{'; '.join(_ocaml_literal(kind, v) for v in GRID[kind])}]")
    for i, (short, text) in enumerate(cases):
        args, res = _grid(SIGNATURES[short])
        lead = LEADING.get(short, ("", ""))[1]
        call = " ".join([f"({text})", *([lead] if lead else []), *(f"a{j}" for j in range(len(args)))])
        if len(res) == 1:
            ok = f"[{_OCAML_SHOW[res]} ({call})]"
            bad = "[exn e]"
        else:
            ok = f"(let (r0, r1) = {call} in [{_OCAML_SHOW[res[0]]} r0; {_OCAML_SHOW[res[1]]} r1])"
            bad = "[exn e; exn e]"
        body = f"(try {ok} with e -> {bad})"
        for j in reversed(range(len(args))):
            op = "List.map" if j == len(args) - 1 else "List.concat_map"
            body = f"{op} (fun a{j} -> {body}) {_ROCQ_LIST[args[j]]}"
        lines.append(f'let () = case "C{i}" ({body})')
    return "\n".join(lines) + "\n"


def _inputs(sig: str) -> list[tuple[int, ...]]:
    args, _ = _grid(sig)
    return list(itertools.product(*(GRID[k] for k in args)))


def compare(short: str, rocq: list[str], ocaml: list[str]) -> dict[str, Any]:
    """Differences between the two result lists of one case."""
    sig = SIGNATURES[short]
    width = len(sig.split(">")[1])
    points = _inputs(sig)
    if len(rocq) != len(points) * width or len(ocaml) != len(points) * width:
        raise SystemExit(f"probe: {short}: {len(rocq)} Rocq and {len(ocaml)} OCaml results for {len(points)} inputs")
    examples: list[dict[str, Any]] = []
    count = 0
    for i, point in enumerate(points):
        r, o = rocq[i * width : (i + 1) * width], ocaml[i * width : (i + 1) * width]
        if r != o:
            count += 1
            if len(examples) < 3:
                examples.append({"arguments": [str(v) for v in point], "rocq": " ".join(r), "ocaml": " ".join(o)})
    return {"points": len(points), "differences": count, "examples": examples}


_BLOCK = re.compile(r"=\s*\[(.*?)\]\s*:\s*list Z", re.S)


def _docker(*args: str, capture: bool = False) -> str:
    done = subprocess.run(["docker", *args], capture_output=True, text=True, encoding="utf-8", errors="replace")
    if done.returncode != 0:
        raise SystemExit(f"docker {' '.join(args[:2])} failed: {done.stderr.strip()[-400:]}")
    return done.stdout if capture else ""


def run(root: Path, image: str) -> dict[str, Any]:
    cases = probe_cases(root)
    names = sorted({c["rocq"] for c in cases})
    shims: dict[str, str] = {}
    for c in cases:
        shims.setdefault(c["shim"], c["shim_file"].rsplit("/", 1)[0] + "/zarith_shim.ml")
    per_shim: dict[str, list[tuple[str, str]]] = {
        s: sorted({(short_name(c["rocq"]), c["ocaml"]) for c in cases if c["shim"] == s}) for s in shims
    }
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "src"
        src.mkdir()
        (src / "probe.v").write_text(rocq_source(names), encoding="utf-8", newline="\n")
        for s, shim_file in shims.items():
            d = src / f"shim_{s}"
            d.mkdir()
            (d / "zarith_shim.ml").write_text(read_text(root / shim_file), encoding="utf-8", newline="\n")
            (d / "probe.ml").write_text(ocaml_source(per_shim[s]), encoding="utf-8", newline="\n")
        script = (
            "cp -r /tmp/src /tmp/work && cd /tmp/work && "
            "(opam exec -- coqc --version | head -1 > versions.txt; opam exec -- ocamlfind ocamlopt -version >> versions.txt; "
            "timeout 900 opam exec -- coqc probe.v > rocq.out 2> rocq.err; echo $? > rocq.status; "
            "for d in shim_*; do (cd $d && timeout 600 opam exec -- ocamlfind ocamlopt -package zarith -linkpkg "
            "zarith_shim.ml probe.ml -o probe > build.log 2>&1 && ./probe > ocaml.out 2> run.err; echo $? > status); done)"
        )
        container = _docker("create", "--network=none", image, "bash", "-lc", script, capture=True).strip()
        try:
            _docker("cp", str(src), f"{container}:/tmp/src")
            _docker("start", "-a", container)
            out = Path(tmp) / "out"
            _docker("cp", f"{container}:/tmp/work", str(out))
        finally:
            subprocess.run(["docker", "rm", "-f", container], capture_output=True)
        if (out / "rocq.status").read_text().strip() != "0":
            raise SystemExit(
                "probe: Rocq failed:\n" + (out / "rocq.err").read_text(encoding="utf-8", errors="replace")[-1500:]
            )
        blocks = _BLOCK.findall((out / "rocq.out").read_text(encoding="utf-8", errors="replace"))
        if len(blocks) != len(names):
            raise SystemExit(f"probe: {len(blocks)} Rocq results for {len(names)} names")
        rocq = {n: [t.strip() for t in b.split(";") if t.strip()] for n, b in zip(names, blocks, strict=True)}
        ocaml: dict[tuple[str, str, str], list[str]] = {}
        for s in shims:
            d = out / f"shim_{s}"
            if (d / "status").read_text().strip() != "0":
                raise SystemExit(
                    f"probe: OCaml failed for shim {s}:\n"
                    + (d / "build.log").read_text(encoding="utf-8", errors="replace")[-2500:]
                )
            rows = (d / "ocaml.out").read_text(encoding="utf-8").splitlines()
            for (short, text), row in zip(per_shim[s], rows, strict=True):
                ocaml[(s, short, text)] = row.split(" ")[1:]
        versions = (out / "versions.txt").read_text(encoding="utf-8").split("\n")
    image_id = _docker("image", "inspect", "--format", "{{.Id}}", image, capture=True).strip()
    records = []
    for c in cases:
        short = short_name(c["rocq"])
        rec = {"rocq": c["rocq"], "ocaml": c["ocaml"], "shim": c["shim"]}
        rec.update(compare(short, rocq[c["rocq"]], ocaml[(c["shim"], short, c["ocaml"])]))
        records.append(rec)
    return {
        "schema": 1,
        "produced_by": "python tools/ledger/realization_probe.py",
        "image": image,
        "image_id": image_id,
        "rocq": versions[0].strip(),
        "ocaml": versions[1].strip() if len(versions) > 1 else "",
        "grid": {k: [str(v) for v in vs] for k, vs in GRID.items()},
        "signatures": dict(sorted(SIGNATURES.items())),
        "note": "No difference means no difference on this grid; it is not a proof.",
        "cases": records,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument(
        "--image", required=True, help="a Track B Rocq image present locally, for example rte-rocq:local"
    )
    args = parser.parse_args()
    report = run(REPO_ROOT, args.image)
    write_text(REPO_ROOT / "ledger" / "extraction_probe.json", dump_json(report))
    differing = sum(1 for c in report["cases"] if c["differences"])
    print(f"extraction probe: {len(report['cases'])} cases, {differing} differ from Rocq on the grid")
    return 0


if __name__ == "__main__":
    sys.exit(main())
