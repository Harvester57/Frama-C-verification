"""Pure-Python Rocq and OCaml source parsing helpers (stdlib only)."""

from __future__ import annotations

import re

OCAML_KEYWORDS: frozenset[str] = frozenset(
    {
        "and",
        "as",
        "assert",
        "asr",
        "begin",
        "class",
        "constraint",
        "do",
        "done",
        "downto",
        "else",
        "end",
        "exception",
        "external",
        "false",
        "for",
        "fun",
        "function",
        "functor",
        "if",
        "in",
        "include",
        "inherit",
        "initializer",
        "land",
        "lazy",
        "let",
        "lor",
        "lsl",
        "lsr",
        "lxor",
        "match",
        "method",
        "mod",
        "module",
        "mutable",
        "new",
        "nonrec",
        "object",
        "of",
        "open",
        "or",
        "private",
        "rec",
        "sig",
        "struct",
        "then",
        "to",
        "true",
        "try",
        "type",
        "val",
        "virtual",
        "when",
        "while",
        "with",
    }
)

_OCAML_TOKEN = re.compile(r"[A-Za-z_][\w']*|[0-9]+|[^\sA-Za-z0-9_]+")
_OCAML_GLOBAL = re.compile(r"^(?:let(?:\s+rec)?|and|val|type|module|exception)\s+([a-z_][\w']*)", re.M)


def strip_coq_comments(text: str) -> str:
    """Strip nested Coq/Rocq `(* ... *)` comments while preserving line breaks and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth == 0 and in_string:
            ch = text[i]
            out.append(ch)
            if ch == '"':
                if i + 1 < n and text[i + 1] == '"':
                    out.append('"')
                    i += 2
                    continue
                in_string = False
            i += 1
        elif depth == 0 and text[i] == '"':
            in_string = True
            out.append('"')
            i += 1
        elif i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def extract_theorems(stripped_text: str, *, include_corollary: bool = False) -> list[str]:
    """Return declared Theorem (and optionally Corollary) names in source order."""
    kw = r"(?:Theorem|Corollary)" if include_corollary else r"Theorem"
    return re.findall(rf"^\s*{kw}\s+([A-Za-z0-9_']+)", stripped_text, re.M)


def extract_lemmas(stripped_text: str) -> list[str]:
    """Return declared Lemma names in source order."""
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", stripped_text, re.M)


def extract_print_assumptions(stripped_text: str) -> tuple[list[str], int]:
    """Return (one-per-line directives, total `Print Assumptions` token count)."""
    directives = re.findall(r"^\s*Print\s+Assumptions\s+([A-Za-z0-9_.']+)\s*\.\s*$", stripped_text, re.M)
    total = len(re.findall(r"\bPrint\s+Assumptions\b", stripped_text))
    return directives, total


def extract_extraction_directives(stripped_text: str, *, include_all_extraction: bool = True) -> list[str]:
    """Return normalized extraction directives from Extract.v / ExtractDiff.v."""
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*(?:\n|$)", stripped_text)]
    if include_all_extraction:
        return [
            s
            for s in sentences
            if s.startswith(("Extract ", "Extraction ", "Set Extraction ", "Unset Extraction "))
            and not s.startswith('Extraction "')
        ]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]


def extract_extraction_roots(stripped_text: str) -> list[str]:
    """Return identifiers listed in `Extraction "..." <roots>.`."""
    m = re.search(r'^Extraction\s+"[^"]+"', stripped_text, re.M)
    if not m:
        m = re.search(r'Extraction\s+"[^"]+"', stripped_text)
        if not m:
            return []
    tail = stripped_text[m.end() :].strip()
    m_end = re.search(r"\.(?:\s|$)", tail)
    body = tail[: m_end.start()].strip() if m_end else tail.rstrip(".").strip()
    return body.split()


def extract_theorem_statement(stripped_text: str, name: str) -> str | None:
    """Return the statement body between `Theorem <name> :` and `Proof.`."""
    m = re.search(
        r"^\s*(?:Theorem|Corollary)\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
        stripped_text,
        re.M | re.S,
    )
    return m.group(1).strip() if m else None


def split_ocaml_blocks(text: str, *, split_module_headers: bool = True) -> list[str]:
    """Split extracted OCaml text on blank lines into top-level definition blocks."""
    if split_module_headers:
        lines: list[str] = []
        for line in text.split("\n"):
            if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
                lines += ["", line, ""]
            else:
                lines.append(line)
        text = "\n".join(lines)
    return [b.strip("\n") for b in text.split("\n\n") if b.strip()]


def ocaml_globals_of(text: str) -> set[str]:
    """Return top-level lowercase OCaml identifiers declared in text."""
    return set(_OCAML_GLOBAL.findall(text))


def alpha_equivalent(
    core_block: str,
    diff_block: str,
    core_globals: set[str],
    diff_globals: set[str],
) -> bool:
    """Check whether two extracted OCaml blocks differ only in local binder renaming."""
    a, b = _OCAML_TOKEN.findall(core_block), _OCAML_TOKEN.findall(diff_block)
    if len(a) != len(b):
        return False
    fwd: dict[str, str] = {}
    bwd: dict[str, str] = {}
    for x, y in zip(a, b, strict=True):
        if x == y and not re.match(r"[a-z_]", x):
            continue
        if not (re.fullmatch(r"[a-z_][\w']*", x) and re.fullmatch(r"[a-z_][\w']*", y)):
            return False
        if x in OCAML_KEYWORDS or y in OCAML_KEYWORDS:
            if x != y:
                return False
            continue
        if x != y and (x in core_globals or y in diff_globals):
            return False
        if fwd.setdefault(x, y) != y or bwd.setdefault(y, x) != x:
            return False
    return True
