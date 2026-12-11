"""Strict fail-closed WhyML (.mlw) parser and structural fingerprinter.

Parses all 12 Frama-C WP ``frama_c_wp/*.mlw`` files (after stripping nested
``(* ... *)`` comments) into ``MlwFileSummary`` objects containing every
obligation (``axiom``, expanded ``clone algebra.AC`` obligations, ``lemma``,
``let [rec] lemma``, ``goal``) and every definition (``type``, ``constant``,
``function``, ``predicate``) with its canonical ``StructuralFingerprint``.
"""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

from .formula_fingerprint import fingerprint_formula
from .ir import (
    MlwDeclaration,
    MlwFileSummary,
    normalize_symbol,
    normalize_type,
    strip_nested_comments,
)

# Regex matching container openers at top level.
_CONTAINER_OPEN_RE = re.compile(r"^\s*(theory|module)\s+([A-Za-z_][A-Za-z0-9_']*)\b")

# Regex matching top-level declaration headers inside a theory/module.
_DECL_START_RE = re.compile(
    r"^\s*(?:"
    r"use\b"
    r"|meta\b"
    r"|clone\b"
    r"|type\b"
    r"|constant\b"
    r"|val\s+function\b"
    r"|function\b"
    r"|predicate\b"
    r"|axiom\b"
    r"|lemma\b"
    r"|goal\b"
    r"|let\s+(?:rec\s+)?(?:ghost\s+)?(?:function|predicate|lemma|constant)\b"
    r"|let\s+rec\s+[a-z_][a-zA-Z0-9_']*\s*\("
    r")"
)

_AC_CLONE_RE = re.compile(
    r"clone\s+algebra\.AC\s+as\s+([A-Za-z_][A-Za-z0-9_']*)\s+with\s+"
    r"type\s+t\s*=\s*([A-Za-z_][A-Za-z0-9_']*)\s*,\s*"
    r"function\s+op\s*=\s*([A-Za-z_][A-Za-z0-9_']*)",
    re.DOTALL,
)


def _strip_by_clause(formula: str) -> str:
    """Strip Why3 proof-hint ``by ... [so ...]`` tail from a lemma/goal statement."""
    # Find top-level `by` keyword (paren depth 0, not inside `match`).
    depth = 0
    i = 0
    n = len(formula)
    while i < n:
        ch = formula[i]
        if ch in "([{":
            depth += 1
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
        elif depth == 0 and formula[i : i + 2] == "by":
            prev_ok = i == 0 or not (formula[i - 1].isalnum() or formula[i - 1] in "_'")
            next_ok = i + 2 == n or not (formula[i + 2].isalnum() or formula[i + 2] in "_'")
            if prev_ok and next_ok:
                return formula[:i].strip()
            i += 2
        else:
            i += 1
    return formula.strip()


def _extract_brace_clauses(text: str, keyword: str) -> list[str]:
    """Extract all ``keyword { ... }`` clauses (e.g. ``requires``, ``ensures``) respecting nesting."""
    results: list[str] = []
    pat = re.compile(rf"\b{keyword}\s*\{{")
    pos = 0
    while True:
        m = pat.search(text, pos)
        if not m:
            break
        start = m.end()
        depth = 1
        i = start
        n = len(text)
        while i < n and depth > 0:
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
            i += 1
        results.append(text[start : i - 1].strip())
        pos = i
    return results


def _parse_param_groups(param_header: str) -> list[tuple[str, str]]:
    """Parse parenthesized WhyML parameter groups like ``(b: block 'a)(or ow: int)(s: seq 'a)``."""
    binders: list[tuple[str, str]] = []
    i = 0
    n = len(param_header)
    while i < n:
        if param_header[i] != "(":
            i += 1
            continue
        depth = 1
        j = i + 1
        while j < n and depth > 0:
            if param_header[j] == "(":
                depth += 1
            elif param_header[j] == ")":
                depth -= 1
            j += 1
        inside = param_header[i + 1 : j - 1].strip()
        if ":" in inside:
            lhs, rhs = inside.split(":", 1)
            norm_t = normalize_type(rhs)
            for nm in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs):
                binders.append((nm, norm_t))
        else:
            for nm in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", inside):
                binders.append((nm, "unknown"))
        i = j
    return binders


def _parse_type_decl(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
) -> MlwDeclaration:
    m = re.match(r"^\s*type\s+([A-Za-z_][A-Za-z0-9_']*)", block)
    if not m:
        raise ValueError(f"{file_name}:{line_no}: malformed type declaration: {block[:80]!r}")
    name = m.group(1)
    constructors: tuple[str, ...] = ()
    body_text = ""
    if "=" in block:
        rhs = block.split("=", 1)[1].strip()
        body_text = rhs
        if rhs.startswith("{") and "}" in rhs:
            # Record type: extract field names as constructors/fields
            inner = rhs[1 : rhs.rfind("}")]
            fields = [f.split(":", 1)[0].strip() for f in inner.split(";") if ":" in f]
            constructors = tuple(normalize_symbol(f) for f in fields if f)
        elif "|" in rhs or re.match(r"^[A-Z][A-Za-z0-9_']*\b", rhs):
            # Check algebraic ADT constructors (uppercase identifiers separated by `|`)
            alts = [a.strip() for a in rhs.split("|") if a.strip()]
            ctors: list[str] = []
            for alt in alts:
                cm = re.match(r"^([A-Z][A-Za-z0-9_']*)\b", alt)
                if cm and "." not in alt.split()[0]:
                    ctors.append(normalize_symbol(cm.group(1)))
            if ctors:
                constructors = tuple(ctors)
    fp = fingerprint_formula(body_text, "whyml", constructors=constructors)
    return MlwDeclaration(
        file=file_name,
        theory=theory,
        container_kind=container_kind,
        kind="type",
        name=name,
        line=line_no,
        raw_statement=block.strip(),
        fingerprint=fp,
        is_obligation=False,
    )


def _parse_constant_decl(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
) -> MlwDeclaration:
    m = re.match(r"^\s*(?:let\s+)?constant\s+([A-Za-z_][A-Za-z0-9_']*)\b", block)
    if not m:
        raise ValueError(f"{file_name}:{line_no}: malformed constant declaration: {block[:80]!r}")
    name = m.group(1)
    rhs = block.split("=", 1)[1].strip() if "=" in block else ""
    fp = fingerprint_formula(rhs, "whyml")
    return MlwDeclaration(
        file=file_name,
        theory=theory,
        container_kind=container_kind,
        kind="constant",
        name=name,
        line=line_no,
        raw_statement=block.strip(),
        fingerprint=fp,
        is_obligation=False,
    )


def _extract_decl_name_and_rest(block: str, prefix_re: str) -> tuple[str, str]:
    m = re.match(
        rf"^\s*{prefix_re}\s+(\([^\)]+\)|[A-Za-z_][A-Za-z0-9_']*)",
        block,
    )
    if not m:
        raise ValueError(f"Malformed declaration header: {block[:80]!r}")
    return m.group(1).strip(), block[m.end() :]


def _split_top_level_eq(text: str) -> tuple[str, str]:
    """Split ``header = body`` at the first top-level ``=`` outside parens/braces/brackets."""
    p_depth = 0
    b_depth = 0
    k_depth = 0
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == "(":
            p_depth += 1
        elif ch == ")":
            p_depth = max(0, p_depth - 1)
        elif ch == "{":
            b_depth += 1
        elif ch == "}":
            b_depth = max(0, b_depth - 1)
        elif ch == "[":
            k_depth += 1
        elif ch == "]":
            k_depth = max(0, k_depth - 1)
        elif ch == "=" and p_depth == 0 and b_depth == 0 and k_depth == 0:
            prev_ch = text[i - 1] if i > 0 else ""
            next_ch = text[i + 1] if i + 1 < n else ""
            if prev_ch not in ("<", ">", "!", ":") and next_ch not in ("=", ">"):
                return text[:i], text[i + 1 :]
        i += 1
    return text, ""


def _parse_func_or_pred_decl(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
    kind: str,
) -> MlwDeclaration:
    if kind == "predicate":
        name, rest = _extract_decl_name_and_rest(block, r"(?:let\s+(?:rec\s+)?(?:ghost\s+)?)?predicate")
    else:
        if re.match(r"^\s*let\s+rec\s+(?!function\b|predicate\b|lemma\b|ghost\b)", block):
            name, rest = _extract_decl_name_and_rest(block, r"let\s+rec")
        else:
            name, rest = _extract_decl_name_and_rest(
                block,
                r"(?:(?:val|let\s+(?:rec\s+)?(?:ghost\s+)?)\s*)?function",
            )
    header, rhs = _split_top_level_eq(rest)
    # Strip requires/ensures/variant from header before parsing param groups
    param_part = re.split(r"\b(?:requires|ensures|variant)\b", header, maxsplit=1)[0]
    if ":" in param_part:
        # Remove return type `: ret_type` outside parentheses
        cleaned_params = []
        depth = 0
        for ch in param_part:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth = max(0, depth - 1)
            elif ch == ":" and depth == 0:
                break
            cleaned_params.append(ch)
        param_part = "".join(cleaned_params)
    params = _parse_param_groups(param_part)
    # Include contracts (requires/ensures) plus body in fingerprint
    reqs = _extract_brace_clauses(header, "requires")
    enss = _extract_brace_clauses(header, "ensures")
    body_combined = " ".join([*reqs, *enss, rhs.strip()]).strip()
    fp = fingerprint_formula(body_combined, "whyml", extra_binders=params)
    return MlwDeclaration(
        file=file_name,
        theory=theory,
        container_kind=container_kind,
        kind=kind,
        name=name,
        line=line_no,
        raw_statement=block.strip(),
        fingerprint=fp,
        is_obligation=False,
    )


def _parse_obligation_decl(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
    kind: str,
) -> MlwDeclaration:
    m = re.match(rf"^\s*{kind}\s+([A-Za-z_][A-Za-z0-9_']*)\s*:(.*)", block, re.DOTALL)
    if not m:
        raise ValueError(f"{file_name}:{line_no}: malformed {kind} declaration: {block[:80]!r}")
    name = m.group(1)
    stmt = _strip_by_clause(m.group(2))
    fp = fingerprint_formula(stmt, "whyml")
    return MlwDeclaration(
        file=file_name,
        theory=theory,
        container_kind=container_kind,
        kind=kind,
        name=name,
        line=line_no,
        raw_statement=stmt,
        fingerprint=fp,
        is_obligation=True,
    )


def _parse_let_lemma_decl(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
) -> MlwDeclaration:
    m = re.match(r"^\s*let\s+(?:rec\s+)?lemma\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*)", block, re.DOTALL)
    if not m:
        raise ValueError(f"{file_name}:{line_no}: malformed let lemma declaration: {block[:80]!r}")
    name = m.group(1)
    rest = m.group(2)
    header, _proof_body = _split_top_level_eq(rest)
    param_part = re.split(r"\b(?:requires|ensures|variant)\b", header, maxsplit=1)[0]
    params = _parse_param_groups(param_part)
    reqs = _extract_brace_clauses(header, "requires")
    enss = _extract_brace_clauses(header, "ensures")
    # Synthesize canonical logical proposition: req_1 -> ... -> (ens_1 /\ ... /\ ens_k)
    concl = " /\\ ".join(enss) if enss else "true"
    logical_prop = " -> ".join([*reqs, concl]) if reqs else concl
    fp = fingerprint_formula(logical_prop, "whyml", extra_binders=params)
    return MlwDeclaration(
        file=file_name,
        theory=theory,
        container_kind=container_kind,
        kind="let_lemma",
        name=name,
        line=line_no,
        raw_statement=logical_prop,
        fingerprint=fp,
        is_obligation=True,
    )


def _expand_ac_clone(
    file_name: str,
    theory: str,
    container_kind: str,
    block: str,
    line_no: int,
) -> list[MlwDeclaration]:
    m = _AC_CLONE_RE.search(block)
    if not m:
        raise ValueError(f"{file_name}:{line_no}: unsupported clone declaration: {block[:80]!r}")
    typ = m.group(2)
    op = m.group(3)
    assoc_stmt = f"forall x y z: {typ}. {op} ({op} x y) z = {op} x ({op} y z)"
    comm_stmt = f"forall x y: {typ}. {op} x y = {op} y x"
    return [
        MlwDeclaration(
            file=file_name,
            theory=theory,
            container_kind=container_kind,
            kind="ac_axiom",
            name=f"{op}_assoc",
            line=line_no,
            raw_statement=assoc_stmt,
            fingerprint=fingerprint_formula(assoc_stmt, "whyml"),
            is_obligation=True,
        ),
        MlwDeclaration(
            file=file_name,
            theory=theory,
            container_kind=container_kind,
            kind="ac_axiom",
            name=f"{op}_comm",
            line=line_no,
            raw_statement=comm_stmt,
            fingerprint=fingerprint_formula(comm_stmt, "whyml"),
            is_obligation=True,
        ),
    ]


def _update_block_nesting(line: str, nesting: int) -> int:
    """Track ``match`` / ``begin`` vs ``end`` nesting inside a declaration body."""
    opens = len(re.findall(r"\b(?:match|begin)\b", line))
    closes = len(re.findall(r"\bend\b", line))
    return nesting + opens - closes


def parse_mlw_text(text: str, file_name: str) -> MlwFileSummary:
    """Parse WhyML source text into a ``MlwFileSummary``."""
    raw_bytes = text.encode("utf-8")
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cleaned = strip_nested_comments(text)
    lines = cleaned.splitlines()

    theories: list[str] = []
    modules: list[str] = []
    declarations: list[MlwDeclaration] = []
    ac_clones = 0

    current_container: str | None = None
    current_kind: str = ""
    current_decl_lines: list[str] = []
    current_decl_start: int = 0
    inner_nesting = 0

    def flush_decl() -> None:
        nonlocal ac_clones
        if not current_decl_lines or current_container is None:
            current_decl_lines.clear()
            return
        block = "\n".join(current_decl_lines).strip()
        start_line = current_decl_start
        current_decl_lines.clear()
        if not block:
            return
        head = block.lstrip()
        if re.match(r"^(?:use|meta)\b", head):
            return
        if re.match(r"^clone\b", head):
            ac_clones += 1
            declarations.extend(_expand_ac_clone(file_name, current_container, current_kind, block, start_line))
            return
        if re.match(r"^type\b", head):
            declarations.append(_parse_type_decl(file_name, current_container, current_kind, block, start_line))
            return
        if re.match(r"^(?:let\s+)?constant\b", head):
            declarations.append(_parse_constant_decl(file_name, current_container, current_kind, block, start_line))
            return
        if re.match(r"^axiom\b", head):
            declarations.append(
                _parse_obligation_decl(file_name, current_container, current_kind, block, start_line, "axiom")
            )
            return
        if re.match(r"^lemma\b", head):
            declarations.append(
                _parse_obligation_decl(file_name, current_container, current_kind, block, start_line, "lemma")
            )
            return
        if re.match(r"^goal\b", head):
            declarations.append(
                _parse_obligation_decl(file_name, current_container, current_kind, block, start_line, "goal")
            )
            return
        if re.match(r"^let\s+(?:rec\s+)?lemma\b", head):
            declarations.append(_parse_let_lemma_decl(file_name, current_container, current_kind, block, start_line))
            return
        if re.match(r"^(?:let\s+(?:rec\s+)?(?:ghost\s+)?)?predicate\b", head):
            declarations.append(
                _parse_func_or_pred_decl(file_name, current_container, current_kind, block, start_line, "predicate")
            )
            return
        if re.match(r"^(?:val\s+function|function|let\s+(?:rec\s+)?(?:ghost\s+)?function|let\s+rec\b)", head):
            declarations.append(
                _parse_func_or_pred_decl(file_name, current_container, current_kind, block, start_line, "function")
            )
            return
        raise ValueError(f"{file_name}:{start_line}: unrecognized declaration: {head[:80]!r}")

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if not stripped:
            continue

        if current_container is None:
            m = _CONTAINER_OPEN_RE.match(line)
            if m:
                current_kind = m.group(1)
                current_container = m.group(2)
                if current_kind == "theory":
                    theories.append(current_container)
                else:
                    modules.append(current_container)
                inner_nesting = 0
                continue
            raise ValueError(f"{file_name}:{idx}: unexpected content outside theory/module: {stripped[:80]!r}")

        # Inside a theory or module
        # Check if this line is the closing `end` of the theory/module (when inner_nesting == 0)
        if inner_nesting == 0 and re.fullmatch(r"end", stripped):
            flush_decl()
            current_container = None
            current_kind = ""
            continue

        # Check if this line starts a new declaration (only when inner_nesting == 0 and not indented deeper inside a let/by)
        if inner_nesting == 0 and _DECL_START_RE.match(line) and not _is_local_let(line, current_decl_lines):
            flush_decl()
            current_decl_lines = [line]
            current_decl_start = idx
            inner_nesting = _update_block_nesting(line, 0)
            continue

        # Continuation of current declaration
        if current_decl_lines:
            current_decl_lines.append(line)
            inner_nesting = max(0, _update_block_nesting(line, inner_nesting))
        else:
            raise ValueError(
                f"{file_name}:{idx}: unexpected line inside {current_kind} {current_container}: {stripped[:80]!r}"
            )

    if current_container is not None:
        raise ValueError(f"{file_name}: unclosed {current_kind} {current_container}")

    return MlwFileSummary(
        file=file_name,
        sha256=sha256,
        size_bytes=len(raw_bytes),
        line_count=len(text.splitlines()),
        theories=tuple(theories),
        modules=tuple(modules),
        ac_clones=ac_clones,
        declarations=tuple(declarations),
    )


def _is_local_let(line: str, current_decl_lines: list[str]) -> bool:
    """Distinguish a local ``let x = ... in`` expression inside a body from a top-level ``let`` decl."""
    stripped = line.lstrip()
    if not stripped.startswith("let "):
        return False
    # Top-level let declarations are `let constant`, `let [rec] [ghost] function`, `let [rec] lemma`,
    # `let predicate`, or `let rec <ident> (` at module indentation (<= 2 spaces).
    if re.match(r"^let\s+(?:(?:rec\s+)?(?:ghost\s+)?(?:function|predicate|lemma)|constant)\b", stripped):
        return False
    indent = len(line) - len(stripped)
    if current_decl_lines and indent > 2:
        return True
    return False


def parse_mlw_file(path: Path) -> MlwFileSummary:
    """Read and parse a single ``.mlw`` file from disk."""
    text = path.read_text(encoding="utf-8")
    return parse_mlw_text(text, path.name)


def parse_mlw_directory(mlw_dir: Path) -> dict[str, MlwFileSummary]:
    """Parse all ``.mlw`` files in ``mlw_dir``, keyed by filename."""
    result: dict[str, MlwFileSummary] = {}
    for p in sorted(mlw_dir.glob("*.mlw")):
        result[p.name] = parse_mlw_file(p)
    return result
