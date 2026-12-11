"""Strict fail-closed Rocq 9.2 realization (.v) parser and fingerprinter.

Parses Rocq realization modules matching the Wave 1 contract:
- Tracks ``Module <Name>. ... End <Name>.`` scopes.
- Extracts every ``Theorem`` / ``Lemma`` / ``Proposition`` / ``Corollary`` / ``Fact``
  and enforces that its proof terminates in ``Qed.`` or ``Defined.`` (never
  ``Admitted.``, ``Abort.``, or containing an ``admit.`` tactic).
- Rejects any ``Axiom`` / ``Parameter`` / ``Conjecture`` / ``Variable`` /
  ``Hypothesis`` declaration inside a realization file.
- Extracts ``Definition`` / ``Fixpoint`` / ``Inductive`` / ``Record`` bodies
  and compiles both theorems and definitions into the same canonical
  ``StructuralFingerprint`` IR as ``whyml_parser``.
"""

from __future__ import annotations

import re
from pathlib import Path

from .formula_fingerprint import _parse_rocq_quantifier, fingerprint_formula, tokenize
from .ir import (
    RocqDefinition,
    RocqFileSummary,
    RocqForbiddenItem,
    RocqTheorem,
    normalize_symbol,
    strip_nested_comments,
)

_THEOREM_RE = re.compile(
    r"^(?:Local\s+|Global\s+)?(Theorem|Lemma|Proposition|Corollary|Fact)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\b(.*)$",
    re.DOTALL,
)

_FORBIDDEN_DECL_RE = re.compile(
    r"^(?:Local\s+|Global\s+)?(Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|"
    r"Variable|Variables|Hypothesis|Hypotheses)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.DOTALL,
)

_MODULE_OPEN_RE = re.compile(r"^Module\s+(?:Export\s+|Import\s+)?([A-Za-z_][A-Za-z0-9_']*)\s*\.$")
_MODULE_ALIAS_RE = re.compile(r"^Module\s+(?:Export\s+|Import\s+)?([A-Za-z_][A-Za-z0-9_']*)\s*:=")
_MODULE_END_RE = re.compile(r"^End\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.$")

_DEF_RE = re.compile(
    r"^(?:Local\s+|Global\s+)?(Definition|Fixpoint)\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?):=(.*)$",
    re.DOTALL,
)

_INDUCTIVE_RE = re.compile(
    r"^(?:Local\s+|Global\s+)?Inductive\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?):=(.*)$",
    re.DOTALL,
)

_RECORD_RE = re.compile(
    r"^(?:Local\s+|Global\s+)?Record\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?):=(.*)$",
    re.DOTALL,
)


def _split_sentences(cleaned: str) -> list[tuple[int, str]]:
    """Split comment-stripped Rocq text into ``(start_line, sentence_text)`` pairs.

    A Rocq sentence terminator is a ``.`` followed by whitespace or EOF (never a
    qualified identifier dot like ``Z.lt`` or ``F32.round``, and never ``..``).
    """
    sentences: list[tuple[int, str]] = []
    n = len(cleaned)
    i = 0
    line = 1
    in_string = False
    buf: list[str] = []
    start_line: int | None = None

    while i < n:
        ch = cleaned[i]
        if start_line is None and not ch.isspace():
            start_line = line

        if ch == '"':
            in_string = not in_string
            buf.append(ch)
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                buf.append(cleaned[i : i + 2])
                if cleaned[i + 1] == "\n":
                    line += 1
                i += 2
                continue
            if ch == "\n":
                line += 1
            buf.append(ch)
            i += 1
            continue

        if ch == "." and (i + 1 == n or cleaned[i + 1].isspace()):
            prev_ch = cleaned[i - 1] if i > 0 else ""
            if prev_ch != ".":
                buf.append(ch)
                stmt = "".join(buf).strip()
                if stmt:
                    sentences.append((start_line if start_line is not None else line, stmt))
                buf.clear()
                start_line = None
                i += 1
                continue

        if ch == "\n":
            line += 1
        buf.append(ch)
        i += 1

    trailing = "".join(buf).strip()
    if trailing:
        sentences.append((start_line if start_line is not None else line, trailing))
    return sentences


def _split_theorem_header_and_stmt(rest: str) -> tuple[list[tuple[str, str]], str]:
    """Split optional pre-colon binders ``(x : Z)`` from ``: <statement>``."""
    # Find top-level `:` outside parens/braces
    p_depth = 0
    b_depth = 0
    colon_idx = -1
    for idx, ch in enumerate(rest):
        if ch == "(":
            p_depth += 1
        elif ch == ")":
            p_depth = max(0, p_depth - 1)
        elif ch == "{":
            b_depth += 1
        elif ch == "}":
            b_depth = max(0, b_depth - 1)
        elif ch == ":" and p_depth == 0 and b_depth == 0:
            # Avoid matching `:=`
            if idx + 1 < len(rest) and rest[idx + 1] == "=":
                continue
            colon_idx = idx
            break
    if colon_idx == -1:
        return [], rest.strip()
    binder_text = rest[:colon_idx].strip()
    stmt = rest[colon_idx + 1 :].strip()
    if stmt.endswith("."):
        stmt = stmt[:-1].strip()
    if not binder_text:
        return [], stmt
    toks = tokenize(binder_text + " ,")
    _, value_binders, _ = _parse_rocq_quantifier(toks, 0)
    return value_binders, stmt


def _parse_def_binders(header_before_assign: str) -> list[tuple[str, str]]:
    """Parse parameter binders from a ``Definition``/``Fixpoint`` header before ``:=``."""
    # Strip trailing return type `: ret_type` outside parens/braces
    p_depth = 0
    b_depth = 0
    colon_idx = -1
    for idx, ch in enumerate(header_before_assign):
        if ch == "(":
            p_depth += 1
        elif ch == ")":
            p_depth = max(0, p_depth - 1)
        elif ch == "{":
            b_depth += 1
        elif ch == "}":
            b_depth = max(0, b_depth - 1)
        elif ch == ":" and p_depth == 0 and b_depth == 0:
            colon_idx = idx
            break
    param_part = header_before_assign[:colon_idx].strip() if colon_idx != -1 else header_before_assign.strip()
    # Strip `{struct x}` annotation if present
    param_part = re.sub(r"\{\s*struct\s+[A-Za-z_][A-Za-z0-9_']*\s*\}", " ", param_part).strip()
    if not param_part:
        return []
    toks = tokenize(param_part + " ,")
    _, value_binders, _ = _parse_rocq_quantifier(toks, 0)
    return value_binders


def parse_rocq_text(text: str, file_name: str) -> RocqFileSummary:
    """Parse Rocq 9.2 realization source text into a ``RocqFileSummary``."""
    cleaned = strip_nested_comments(text)
    sentences = _split_sentences(cleaned)

    module_stack: list[str] = []
    seen_modules: list[str] = []
    theorems: list[RocqTheorem] = []
    definitions: list[RocqDefinition] = []
    forbidden: list[RocqForbiddenItem] = []

    def current_module() -> str:
        return module_stack[-1] if module_stack else "<top>"

    idx = 0
    n = len(sentences)
    while idx < n:
        line_no, sent = sentences[idx]

        # Track Module / End scopes
        m_alias = _MODULE_ALIAS_RE.match(sent)
        if m_alias:
            idx += 1
            continue
        m_open = _MODULE_OPEN_RE.match(sent)
        if m_open:
            mod_name = m_open.group(1)
            module_stack.append(mod_name)
            if mod_name not in seen_modules:
                seen_modules.append(mod_name)
            idx += 1
            continue
        m_end = _MODULE_END_RE.match(sent)
        if m_end:
            end_name = m_end.group(1)
            if module_stack and module_stack[-1] == end_name:
                module_stack.pop()
            idx += 1
            continue

        # Forbidden Axiom/Parameter/Conjecture/Variable/Hypothesis declarations
        m_forb = _FORBIDDEN_DECL_RE.match(sent)
        if m_forb:
            forbidden.append(
                RocqForbiddenItem(
                    file=file_name,
                    module=current_module(),
                    kind=m_forb.group(1),
                    name=m_forb.group(2),
                    line=line_no,
                    detail=f"Forbidden {m_forb.group(1)} declaration `{m_forb.group(2)}` in realization file",
                )
            )
            idx += 1
            continue

        # Theorem / Lemma declarations
        m_thm = _THEOREM_RE.match(sent)
        if m_thm:
            kind = m_thm.group(1)
            name = m_thm.group(2)
            rest = m_thm.group(3)
            extra_binders, stmt = _split_theorem_header_and_stmt(rest)

            # Advance through proof sentences until Qed./Defined./Admitted./Abort.
            terminator = "MISSING"
            admit_tactic_lines: list[int] = []
            j = idx + 1
            while j < n:
                p_line, p_sent = sentences[j]
                p_clean = p_sent.strip()
                if p_clean in ("Qed.", "Defined.", "Admitted.", "Abort."):
                    terminator = p_clean[:-1]
                    j += 1
                    break
                # Stop early if next top-level declaration begins without terminator
                if (
                    _THEOREM_RE.match(p_clean)
                    or _FORBIDDEN_DECL_RE.match(p_clean)
                    or _MODULE_OPEN_RE.match(p_clean)
                    or _MODULE_END_RE.match(p_clean)
                ):
                    break
                if re.search(r"\badmit\b", p_clean):
                    admit_tactic_lines.append(p_line)
                j += 1

            if terminator not in ("Qed", "Defined"):
                forbidden.append(
                    RocqForbiddenItem(
                        file=file_name,
                        module=current_module(),
                        kind=terminator,
                        name=name,
                        line=line_no,
                        detail=f"Theorem `{name}` terminated with `{terminator}` instead of `Qed.`",
                    )
                )
            for a_line in admit_tactic_lines:
                forbidden.append(
                    RocqForbiddenItem(
                        file=file_name,
                        module=current_module(),
                        kind="admit",
                        name=name,
                        line=a_line,
                        detail=f"Theorem `{name}` contains forbidden `admit` tactic at line {a_line}",
                    )
                )

            fp = fingerprint_formula(stmt, "rocq", extra_binders=extra_binders)
            theorems.append(
                RocqTheorem(
                    file=file_name,
                    module=current_module(),
                    kind=kind,
                    name=name,
                    line=line_no,
                    raw_statement=stmt,
                    terminator=terminator,
                    fingerprint=fp,
                )
            )
            idx = j
            continue

        # Inductive type declarations
        m_ind = _INDUCTIVE_RE.match(sent)
        if m_ind:
            name = m_ind.group(1)
            rhs = m_ind.group(3).rstrip(".").strip()
            alts = [a.strip() for a in rhs.split("|") if a.strip()]
            ctors: list[str] = []
            for alt in alts:
                cm = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\b", alt)
                if cm:
                    ctors.append(normalize_symbol(cm.group(1)))
            fp = fingerprint_formula(rhs, "rocq", constructors=tuple(ctors))
            definitions.append(
                RocqDefinition(
                    file=file_name,
                    module=current_module(),
                    kind="Inductive",
                    name=name,
                    line=line_no,
                    raw_body=rhs,
                    fingerprint=fp,
                )
            )
            idx += 1
            continue

        # Record declarations
        m_rec = _RECORD_RE.match(sent)
        if m_rec:
            name = m_rec.group(1)
            rhs = m_rec.group(3).rstrip(".").strip()
            ctors = []
            if "{" in rhs and "}" in rhs:
                inner = rhs[rhs.find("{") + 1 : rhs.rfind("}")]
                for fld in inner.split(";"):
                    if ":" in fld:
                        fn = fld.split(":", 1)[0].strip()
                        if fn:
                            ctors.append(normalize_symbol(fn))
            fp = fingerprint_formula(rhs, "rocq", constructors=tuple(ctors))
            definitions.append(
                RocqDefinition(
                    file=file_name,
                    module=current_module(),
                    kind="Record",
                    name=name,
                    line=line_no,
                    raw_body=rhs,
                    fingerprint=fp,
                )
            )
            idx += 1
            continue

        # Definition / Fixpoint declarations
        m_def = _DEF_RE.match(sent)
        if m_def:
            kind = m_def.group(1)
            name = m_def.group(2)
            header = m_def.group(3)
            body = m_def.group(4).rstrip(".").strip()
            params = _parse_def_binders(header)
            fp = fingerprint_formula(body, "rocq", extra_binders=params)
            definitions.append(
                RocqDefinition(
                    file=file_name,
                    module=current_module(),
                    kind=kind,
                    name=name,
                    line=line_no,
                    raw_body=body,
                    fingerprint=fp,
                )
            )
            idx += 1
            continue

        # Catch standalone Admitted. / admit. outside tracked theorem
        if sent.strip() == "Admitted.":
            forbidden.append(
                RocqForbiddenItem(
                    file=file_name,
                    module=current_module(),
                    kind="Admitted",
                    name="<standalone>",
                    line=line_no,
                    detail="Standalone `Admitted.` found in realization file",
                )
            )
        idx += 1

    return RocqFileSummary(
        file=file_name,
        modules=tuple(seen_modules),
        theorems=tuple(theorems),
        definitions=tuple(definitions),
        forbidden=tuple(forbidden),
    )


def parse_rocq_file(path: Path) -> RocqFileSummary:
    """Read and parse a single Rocq ``.v`` realization file."""
    return parse_rocq_text(path.read_text(encoding="utf-8"), path.name)
