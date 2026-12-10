"""Iterative, fail-closed S-expression parser for SMT-LIB2, CVC5 ALF/CPC, and Z3 proof logs.

Handles deeply nested Z3 ``(let ...)`` proof DAGs without hitting Python's recursion limit,
preserves quoted symbols (``|...|``), string literals (``"..."``), bitvector literals
(``#b...`` / ``#x...``), keywords (``:rule``), and ignores ``;`` line comments.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypeGuard


class SExprError(ValueError):
    """Raised on malformed or unbalanced S-expression input."""


@dataclass(frozen=True)
class SExprAtom:
    """Atomic token in an S-expression (symbol, numeral, keyword, string, or bitvector)."""

    value: str
    is_string: bool = False
    is_quoted_symbol: bool = False

    def __str__(self) -> str:
        return self.value


@dataclass(frozen=True)
class SExprList:
    """Parenthesized list of child S-expressions."""

    items: tuple[SExpr, ...]

    def __len__(self) -> int:
        return len(self.items)

    def __getitem__(self, idx: int) -> SExpr:
        return self.items[idx]

    def __iter__(self):
        return iter(self.items)


SExpr = SExprAtom | SExprList


def is_atom(node: SExpr, value: str | None = None) -> TypeGuard[SExprAtom]:
    """Return True if ``node`` is an ``SExprAtom`` (optionally matching ``value``)."""
    if not isinstance(node, SExprAtom):
        return False
    return value is None or node.value == value


def is_list(node: SExpr, head: str | None = None) -> TypeGuard[SExprList]:
    """Return True if ``node`` is an ``SExprList`` (optionally with head atom ``head``)."""
    if not isinstance(node, SExprList):
        return False
    if head is None:
        return True
    return len(node.items) > 0 and isinstance(node.items[0], SExprAtom) and node.items[0].value == head


def atom_str(node: SExpr) -> str:
    """Extract atom text or raise ``SExprError``."""
    if not isinstance(node, SExprAtom):
        raise SExprError(f"Expected SExprAtom, got SExprList of length {len(node.items)}")
    return node.value


def parse_sexprs(text: str) -> list[SExpr]:
    """Parse a stream of S-expressions iteratively (stack-based, recursion-free)."""
    n = len(text)
    i = 0
    stack: list[list[SExpr]] = [[]]

    while i < n:
        ch = text[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            # Line comment
            nl = text.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            continue
        if ch == "(":
            stack.append([])
            i += 1
            continue
        if ch == ")":
            if len(stack) <= 1:
                raise SExprError(f"Unmatched closing parenthesis at offset {i}")
            completed = SExprList(tuple(stack.pop()))
            stack[-1].append(completed)
            i += 1
            continue
        if ch == '"':
            # SMT-LIB2 string literal: "" escapes a literal quote inside string
            start = i
            i += 1
            buf: list[str] = ['"']
            closed = False
            while i < n:
                c = text[i]
                if c == '"':
                    if i + 1 < n and text[i + 1] == '"':
                        buf.append('""')
                        i += 2
                        continue
                    buf.append('"')
                    i += 1
                    closed = True
                    break
                buf.append(c)
                i += 1
            if not closed:
                raise SExprError(f"Unterminated string literal starting at offset {start}")
            stack[-1].append(SExprAtom("".join(buf), is_string=True))
            continue
        if ch == "|":
            # SMT-LIB2 quoted symbol |...|
            start = i
            end = text.find("|", i + 1)
            if end == -1:
                raise SExprError(f"Unterminated quoted symbol starting at offset {start}")
            tok = text[start : end + 1]
            stack[-1].append(SExprAtom(tok, is_quoted_symbol=True))
            i = end + 1
            continue

        # Ordinary symbol / numeral / keyword / bitvector literal
        start = i
        while i < n and text[i] not in ' \t\r\n();"|':
            i += 1
        tok = text[start:i]
        stack[-1].append(SExprAtom(tok))

    if len(stack) != 1:
        raise SExprError(f"Unclosed parenthesis: {len(stack) - 1} open list(s) at EOF")
    return stack[0]


def format_sexpr(node: SExpr) -> str:
    """Iteratively serialize an ``SExpr`` back into canonical space-normalized text."""
    tokens: list[str] = []
    frame_stack: list[tuple[SExpr, int]] = [(node, 0)]
    while frame_stack:
        cur, idx = frame_stack.pop()
        if isinstance(cur, SExprAtom):
            tokens.append(cur.value)
            continue
        if idx == 0:
            tokens.append("(")
        if idx < len(cur.items):
            if idx > 0:
                tokens.append(" ")
            frame_stack.append((cur, idx + 1))
            frame_stack.append((cur.items[idx], 0))
        else:
            tokens.append(")")
    return "".join(tokens)
