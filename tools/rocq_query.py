#!/usr/bin/env python3
"""Zero-dependency Rocq 9.2 coqidetop XML query and goal-inspection helper.

Designed to run inside warm offline Track B Docker containers managed by
``tools/rocq_dev.ps1`` (no external Python packages, no coq-lsp rebuild).

Provides:
- ``query``: Run ``Search``, ``About``, ``Print``, ``Check``, or ``Locate`` in
  the environment of a ``.v`` file (header-only or up to ``--line N``) with an
  adaptive ``ResultReducer`` that caps output size, filters noisy stdlib
  prefixes by default, and ranks entries by identifier overlap.
- ``goals``: Inspect focused proof subgoals at ``--line N`` of a ``.v`` file,
  optionally probing a one-shot tactic wrapped in ``timeout`` and pre-screened
  against runaway-tactic patterns.
"""

from __future__ import annotations

import argparse
import os
import re
import select
import subprocess
import sys
import time
import xml.etree.ElementTree as ET
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from xml.sax.saxutils import escape as xml_escape

DEFAULT_EXCLUDED_PREFIXES: tuple[str, ...] = (
    "Corelib.",
    "Stdlib.Init.",
    "Stdlib.Logic.",
    "Ltac2.",
)

# Runaway or unsafe tactic patterns rejected before sending to coqidetop.
DANGEROUS_TACTIC_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("unguarded_repeat", re.compile(r"\brepeat\s*\(", re.IGNORECASE)),
    ("large_do_loop", re.compile(r"\bdo\s+[1-9]\d{2,}\b", re.IGNORECASE)),
    ("huge_numeric_apply", re.compile(r"\bapply\b.*\bwith\b.*-?\d{7,}", re.IGNORECASE)),
)

ADMIT_TACTIC_PATTERN: re.Pattern[str] = re.compile(r"\b(?:admit|Admitted|Abort|give_up)\b")

_QUERY_CMD_PREFIXES: tuple[str, ...] = (
    "Search",
    "About",
    "Print",
    "Check",
    "Locate",
    "Show",
)

_HEADER_SENTENCE_RE: re.Pattern[str] = re.compile(
    r"^\s*(?:From\s+\S+\s+Require|Require|Import|Export|Open\s+Scope|Local\s+Open\s+Scope|Global\s+Open\s+Scope|Declare\s+Scope|Notation|Local\s+Notation|Infix)\b"
)

_IDENT_RE: re.Pattern[str] = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")

_DUNE_NAME_RE: re.Pattern[str] = re.compile(r"\(\s*name\s+([A-Za-z0-9_]+)\s*\)")


class CoqSessionDesync(RuntimeError):
    """Raised when the coqidetop XML session times out or loses synchronization."""


@dataclass(frozen=True)
class SentenceSpan:
    """One Vernac sentence with 1-based start and end line numbers."""

    text: str
    start_line: int
    end_line: int


@dataclass(frozen=True)
class GoalItem:
    """One focused Rocq proof goal."""

    goal_id: str
    hypotheses: tuple[str, ...]
    conclusion: str


@dataclass(frozen=True)
class ReducedResult:
    """Result of applying adaptive size/relevance reduction to query output."""

    text: str
    total_entries: int
    kept_entries: int
    original_chars: int
    truncated: bool


def check_tactic_safety(tactic: str, *, allow_admit: bool = False) -> list[str]:
    """Return a list of safety violation tags for a user-supplied probe tactic."""
    stripped = tactic.strip()
    if not stripped:
        return ["empty_tactic"]
    violations: list[str] = []
    for tag, pattern in DANGEROUS_TACTIC_PATTERNS:
        if pattern.search(stripped):
            violations.append(tag)
    if not allow_admit and ADMIT_TACTIC_PATTERN.search(stripped):
        violations.append("forbidden_admit_or_abort")
    return violations


def wrap_tactic_with_timeout(tactic: str, timeout_sec: int) -> str:
    """Wrap a single tactic sentence in Rocq's built-in ``timeout`` tactical."""
    body = tactic.strip()
    if body.endswith("."):
        body = body[:-1].strip()
    if timeout_sec <= 0:
        return f"{body}."
    return f"timeout {timeout_sec} ({body})."


def discover_dune_loadpaths(workspace_root: Path) -> list[tuple[str, Path]]:
    """Map compiled Dune theory build directories under ``workspace_root`` to ``(theory_name, dir)``."""
    mappings: list[tuple[str, Path]] = []
    build_root = workspace_root / "_build" / "default"
    for child in sorted(workspace_root.iterdir(), key=lambda p: p.name):
        if not child.is_dir() or child.name.startswith(".") or child.name == "_build":
            continue
        dune_file = child / "dune"
        if not dune_file.is_file():
            continue
        content = dune_file.read_text(encoding="utf-8", errors="replace")
        match = _DUNE_NAME_RE.search(content)
        if not match:
            continue
        theory = match.group(1)
        compiled_dir = build_root / child.name
        if compiled_dir.is_dir():
            mappings.append((theory, compiled_dir))
        else:
            mappings.append((theory, child))
    return mappings


def split_vernac_sentences(source: str, *, max_line: int | None = None) -> list[SentenceSpan]:
    """Split Rocq source into top-level Vernac sentences, respecting nested comments and strings."""
    spans: list[SentenceSpan] = []
    n = len(source)
    i = 0
    line = 1
    depth = 0
    in_string = False
    buf: list[str] = []
    sent_start_line: int | None = None

    while i < n:
        ch = source[i]
        if max_line is not None and line > max_line and not buf:
            break

        if depth == 0 and in_string:
            buf.append(ch)
            if ch == "\n":
                line += 1
            elif ch == '"':
                if i + 1 < n and source[i + 1] == '"':
                    buf.append('"')
                    i += 2
                    continue
                in_string = False
            i += 1
            continue

        if i + 1 < n and ch == "(" and source[i + 1] == "*":
            depth += 1
            i += 2
            continue

        if depth > 0:
            if i + 1 < n and ch == "*" and source[i + 1] == ")":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                line += 1
                if buf:
                    buf.append("\n")
            i += 1
            continue

        if ch == '"':
            if sent_start_line is None:
                sent_start_line = line
            in_string = True
            buf.append(ch)
            i += 1
            continue

        if ch == "\n":
            if buf:
                buf.append(ch)
            line += 1
            i += 1
            continue

        if not ch.isspace() and sent_start_line is None:
            sent_start_line = line

        # Standalone Rocq proof bullets at statement start: {, }, -, --, +, ++, *, **
        if not buf and ch in "{}":
            if max_line is None or line <= max_line:
                spans.append(SentenceSpan(text=ch, start_line=line, end_line=line))
            sent_start_line = None
            i += 1
            continue

        if not buf and ch in "-+*":
            j = i
            while j < n and source[j] == ch:
                j += 1
            if j == n or source[j].isspace() or source[j] in "{}":
                bullet = source[i:j]
                if max_line is None or line <= max_line:
                    spans.append(SentenceSpan(text=bullet, start_line=line, end_line=line))
                sent_start_line = None
                i = j
                continue

        if buf or not ch.isspace():
            buf.append(ch)

        # Sentence terminator: '.' followed by whitespace or EOF, and NOT part of '..' or qualified Module.ident
        if ch == ".":
            prev_ch = source[i - 1] if i > 0 else ""
            next_ch = source[i + 1] if i + 1 < n else ""
            if prev_ch != "." and (next_ch == "" or next_ch.isspace()):
                sentence = "".join(buf).strip()
                end_l = line
                if sentence and (max_line is None or end_l <= max_line):
                    spans.append(
                        SentenceSpan(
                            text=sentence,
                            start_line=sent_start_line or end_l,
                            end_line=end_l,
                        )
                    )
                buf = []
                sent_start_line = None
                if max_line is not None and line > max_line:
                    break
        i += 1

    return spans


def extract_header_sentences(source: str) -> list[SentenceSpan]:
    """Return leading import/scope/notation sentences from a Rocq file."""
    header: list[SentenceSpan] = []
    for span in split_vernac_sentences(source):
        if _HEADER_SENTENCE_RE.match(span.text):
            header.append(span)
        elif header:
            break
    return header


def _normalize_xml_entities(raw_xml: str) -> str:
    """Replace HTML entities emitted by coqidetop richpp (such as &nbsp;) with XML-safe forms."""
    return raw_xml.replace("&nbsp;", " ")


def _extract_richpp_text(elem: ET.Element) -> str:
    """Flatten a coqidetop ``<richpp>`` or ``<pp>`` subtree into clean plain text."""
    return "".join(elem.itertext()).replace("\u00a0", " ").strip()


def parse_coqidetop_elements(xml_chunk: str) -> list[ET.Element]:
    """Parse one or more concatenated XML elements emitted by coqidetop."""
    cleaned = _normalize_xml_entities(xml_chunk).strip()
    if not cleaned:
        return []
    root = ET.fromstring(f"<coq_stream>{cleaned}</coq_stream>")
    return list(root)


def parse_goals_value(value_elem: ET.Element) -> list[GoalItem]:
    """Extract focused goals from a ``<value val="good">`` response to ``<call val="Goal">``."""
    option_elem = value_elem.find("option")
    if option_elem is None or option_elem.attrib.get("val") == "none":
        return []
    goals_elem = option_elem.find("goals")
    if goals_elem is None:
        return []
    lists = goals_elem.findall("list")
    if not lists:
        return []
    focused_list = lists[0]
    out: list[GoalItem] = []
    for g in focused_list.findall("goal"):
        gid_elem = g.find("string")
        gid = gid_elem.text.strip() if (gid_elem is not None and gid_elem.text) else "?"
        hyp_list = g.find("list")
        hyps: list[str] = []
        if hyp_list is not None:
            for h in list(hyp_list):
                txt = _extract_richpp_text(h)
                if txt:
                    hyps.append(txt)
        # Rocq 9.2 <goal> children: [id <string>, hyps <list>, conclusion <richpp>, optional name <option>]
        children = list(g)
        concl_elem = children[2] if len(children) >= 3 else (children[-1] if children else None)
        concl = _extract_richpp_text(concl_elem) if concl_elem is not None else ""
        out.append(GoalItem(goal_id=gid, hypotheses=tuple(hyps), conclusion=concl))
    return out


def parse_feedback_messages(elements: Sequence[ET.Element]) -> list[tuple[str, str]]:
    """Extract ``(level, text)`` pairs from ``<feedback>`` message elements."""
    messages: list[tuple[str, str]] = []
    for elem in elements:
        if elem.tag != "feedback":
            continue
        fc = elem.find("feedback_content")
        if fc is None or fc.attrib.get("val") != "message":
            continue
        msg = fc.find("message")
        if msg is None:
            continue
        lvl_elem = msg.find("message_level")
        level = lvl_elem.attrib.get("val", "notice") if lvl_elem is not None else "notice"
        richpp = msg.find("richpp")
        if richpp is not None:
            txt = _extract_richpp_text(richpp)
        else:
            txt = _extract_richpp_text(msg)
        if txt:
            messages.append((level, txt))
    return messages


def parse_value_error(value_elem: ET.Element) -> str:
    """Format a ``<value val="fail">`` error element into readable text."""
    richpp = value_elem.find("richpp")
    if richpp is not None:
        return _extract_richpp_text(richpp)
    return _extract_richpp_text(value_elem)


def _split_search_entries(messages: Sequence[str]) -> list[str]:
    """Normalize coqidetop notice messages into individual Search/Print entries."""
    entries: list[str] = []
    for msg in messages:
        stripped = msg.strip()
        if not stripped:
            continue
        entries.append(stripped)
    return entries


def reduce_query_output(
    messages: Sequence[str],
    *,
    query_text: str = "",
    goal_context: str = "",
    max_chars: int = 1200,
    max_entries: int = 15,
    exclude_prefixes: Sequence[str] = DEFAULT_EXCLUDED_PREFIXES,
) -> ReducedResult:
    """Filter noisy stdlib prefixes, rank by identifier overlap, and cap query output."""
    raw_entries = _split_search_entries(messages)
    original_chars = sum(len(e) for e in raw_entries) + max(0, len(raw_entries) - 1)
    if not raw_entries:
        return ReducedResult(text="(no output)", total_entries=0, kept_entries=0, original_chars=0, truncated=False)

    is_search = query_text.lstrip().startswith("Search")
    filtered: list[str] = []
    for entry in raw_entries:
        if is_search and exclude_prefixes:
            head = entry.split(":", 1)[0].strip()
            if any(head.startswith(pref) for pref in exclude_prefixes):
                continue
        filtered.append(entry)

    # Fall back to unfiltered entries if prefix filtering removed everything
    candidates = filtered if filtered else raw_entries
    total_entries = len(candidates)

    if is_search and (goal_context or query_text):
        focus_tokens = set(_IDENT_RE.findall(goal_context)) | set(_IDENT_RE.findall(query_text))
        focus_tokens -= {"Search", "forall", "exists", "Prop", "Set", "Type", "in", "by", "let"}

        def _score(item: tuple[int, str]) -> tuple[int, int]:
            idx, entry = item
            entry_tokens = set(_IDENT_RE.findall(entry))
            overlap = len(entry_tokens & focus_tokens)
            return (-overlap, idx)

        ranked = [e for _, e in sorted(enumerate(candidates), key=_score)]
    else:
        ranked = list(candidates)

    kept: list[str] = []
    used_chars = 0
    truncated = False
    for entry in ranked:
        if len(kept) >= max_entries:
            truncated = True
            break
        added = len(entry) + (1 if kept else 0)
        if kept and used_chars + added > max_chars:
            truncated = True
            break
        if not kept and len(entry) > max_chars:
            kept.append(entry[: max(64, max_chars - 24)].rstrip() + " ... [truncated]")
            truncated = True
            break
        kept.append(entry)
        used_chars += added

    if len(kept) < total_entries:
        truncated = True

    body = "\n".join(kept)
    if truncated:
        omitted_entries = total_entries - len(kept)
        omitted_chars = max(0, original_chars - len(body))
        body += f"\n... (showing {len(kept)}/{total_entries} entries; {omitted_entries} omitted, ~{omitted_chars} chars reduced)"

    return ReducedResult(
        text=body,
        total_entries=total_entries,
        kept_entries=len(kept),
        original_chars=original_chars,
        truncated=truncated,
    )


class CoqIdeTopClient:
    """Minimal synchronous client for Rocq 9.2 ``coqidetop -main-channel stdfds``."""

    def __init__(
        self,
        loadpaths: Sequence[tuple[str, Path]] = (),
        *,
        topfile: Path | None = None,
        timeout_sec: float = 30.0,
        coqidetop_bin: str = "coqidetop",
    ) -> None:
        cmd: list[str] = [coqidetop_bin, "-main-channel", "stdfds", "-async-proofs", "off"]
        for theory, directory in loadpaths:
            cmd.extend(["-Q", str(directory), theory])
        if topfile is not None:
            cmd.extend(["-topfile", str(topfile)])
        self.cmd = cmd
        self.timeout_sec = timeout_sec
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._buf = ""
        self.state_id = 0

    def close(self) -> None:
        if self._proc.poll() is None:
            try:
                self._proc.terminate()
                self._proc.wait(timeout=2.0)
            except Exception:
                self._proc.kill()

    def __enter__(self) -> CoqIdeTopClient:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def _call(self, payload_xml: str, *, timeout_sec: float | None = None) -> tuple[ET.Element, list[ET.Element]]:
        assert self._proc.stdin is not None and self._proc.stdout is not None
        deadline = time.monotonic() + (timeout_sec if timeout_sec is not None else self.timeout_sec)
        try:
            self._proc.stdin.write(payload_xml.encode("utf-8"))
            self._proc.stdin.flush()
        except OSError as exc:
            raise CoqSessionDesync(f"Failed writing to coqidetop stdin: {exc}") from exc

        feedbacks: list[ET.Element] = []
        fd = self._proc.stdout.fileno()
        while True:
            end_idx = self._buf.find("</value>")
            if end_idx != -1:
                raw_chunk = self._buf[: end_idx + len("</value>")]
                self._buf = self._buf[end_idx + len("</value>") :]
                try:
                    elems = parse_coqidetop_elements(raw_chunk)
                except ET.ParseError as exc:
                    raise CoqSessionDesync(f"Malformed coqidetop XML: {exc}") from exc
                value_elem: ET.Element | None = None
                for elem in elems:
                    if elem.tag == "value":
                        value_elem = elem
                    else:
                        feedbacks.append(elem)
                if value_elem is not None:
                    return value_elem, feedbacks

            remaining = deadline - time.monotonic()
            if remaining <= 0:
                self.close()
                raise CoqSessionDesync(f"coqidetop timed out after {timeout_sec or self.timeout_sec:.1f}s")

            ready, _, _ = select.select([self._proc.stdout], [], [], min(remaining, 0.5))
            if not ready:
                if self._proc.poll() is not None:
                    stderr_tail = ""
                    if self._proc.stderr is not None:
                        stderr_tail = self._proc.stderr.read().decode("utf-8", errors="replace")[-300:]
                    raise CoqSessionDesync(f"coqidetop exited unexpectedly (rc={self._proc.returncode}): {stderr_tail}")
                continue

            chunk = os.read(fd, 65536)
            if not chunk:
                raise CoqSessionDesync("Unexpected EOF from coqidetop stdout")
            self._buf += chunk.decode("utf-8", errors="replace")

    def init(self) -> int:
        val, _ = self._call('<call val="Init"><option val="none"/></call>')
        if val.attrib.get("val") != "good":
            raise CoqSessionDesync(f"Init failed: {parse_value_error(val)}")
        sid = val.find("state_id")
        if sid is None or "val" not in sid.attrib:
            raise CoqSessionDesync("Init returned no state_id")
        self.state_id = int(sid.attrib["val"])
        return self.state_id

    def add(self, sentence: str, *, verbose: bool = False) -> tuple[bool, int, str]:
        escaped = xml_escape(sentence)
        v_str = "true" if verbose else "false"
        xml = (
            f'<call val="Add"><pair><pair><pair><pair>'
            f"<string>{escaped}</string><int>0</int></pair>"
            f'<pair><state_id val="{self.state_id}"/><bool val="{v_str}"/></pair></pair>'
            f"<int>0</int></pair><pair><int>0</int><int>0</int></pair></pair></call>"
        )
        val, fbs = self._call(xml)
        if val.attrib.get("val") != "good":
            return False, self.state_id, parse_value_error(val)
        sid_elem = val.find(".//state_id")
        if sid_elem is not None and "val" in sid_elem.attrib:
            self.state_id = int(sid_elem.attrib["val"])
        msgs = [txt for lvl, txt in parse_feedback_messages(fbs) if lvl == "error"]
        if msgs:
            return False, self.state_id, "\n".join(msgs)
        return True, self.state_id, ""

    def status(self, *, force: bool = True) -> tuple[bool, str]:
        f_str = "true" if force else "false"
        val, fbs = self._call(f'<call val="Status"><bool val="{f_str}"/></call>')
        if val.attrib.get("val") != "good":
            return False, parse_value_error(val)
        errs = [txt for lvl, txt in parse_feedback_messages(fbs) if lvl == "error"]
        if errs:
            return False, "\n".join(errs)
        return True, ""

    def goal(self) -> tuple[bool, list[GoalItem], str]:
        val, fbs = self._call('<call val="Goal"><unit/></call>')
        if val.attrib.get("val") != "good":
            return False, [], parse_value_error(val)
        errs = [txt for lvl, txt in parse_feedback_messages(fbs) if lvl == "error"]
        if errs:
            return False, [], "\n".join(errs)
        return True, parse_goals_value(val), ""

    def query(self, cmd_text: str) -> tuple[bool, list[str], str]:
        normalized = cmd_text.strip()
        if not normalized.endswith("."):
            normalized += "."
        escaped = xml_escape(normalized)
        xml = (
            f'<call val="Query"><pair><route_id val="0"/>'
            f'<pair><string>{escaped}</string><state_id val="{self.state_id}"/></pair></pair></call>'
        )
        val, fbs = self._call(xml)
        if val.attrib.get("val") != "good":
            return False, [], parse_value_error(val)
        msgs = parse_feedback_messages(fbs)
        errs = [txt for lvl, txt in msgs if lvl == "error"]
        if errs:
            return False, [], "\n".join(errs)
        notices = [txt for lvl, txt in msgs if lvl != "error"]
        return True, notices, ""


def format_goals(goals: Sequence[GoalItem]) -> str:
    """Render focused goals in compact human-readable Rocq style."""
    if not goals:
        return "(no focused goals)"
    blocks: list[str] = [f"{len(goals)} focused goal(s):"]
    for idx, g in enumerate(goals, 1):
        blocks.append(f"--- Goal {idx} (id={g.goal_id}) ---")
        for h in g.hypotheses:
            blocks.append(f"  {h}")
        blocks.append("  ============================")
        blocks.append(f"  {g.conclusion}")
    return "\n".join(blocks)


def _advance_to_position(
    client: CoqIdeTopClient,
    source: str,
    *,
    max_line: int | None,
    header_only: bool,
) -> tuple[bool, str]:
    spans = extract_header_sentences(source) if header_only else split_vernac_sentences(source, max_line=max_line)
    for span in spans:
        ok, _, err = client.add(span.text)
        if not ok:
            return False, f"Line {span.start_line}-{span.end_line}: {err}"
    ok_st, err_st = client.status(force=True)
    if not ok_st:
        return False, err_st
    return True, ""


def _cmd_query(args: argparse.Namespace) -> int:
    workspace = Path(args.workspace).resolve()
    v_file = (workspace / args.file).resolve() if not Path(args.file).is_absolute() else Path(args.file).resolve()
    if not v_file.is_file():
        print(f"ERROR: Rocq source file not found: {v_file}", file=sys.stderr)
        return 2

    cmd_text = args.cmd.strip()
    if not any(cmd_text.startswith(prefix) for prefix in _QUERY_CMD_PREFIXES):
        print(
            f"ERROR: Query must start with one of {_QUERY_CMD_PREFIXES}; got: {cmd_text!r}",
            file=sys.stderr,
        )
        return 2

    source = v_file.read_text(encoding="utf-8", errors="replace")
    loadpaths = discover_dune_loadpaths(workspace)

    try:
        with CoqIdeTopClient(loadpaths, topfile=v_file, timeout_sec=args.timeout) as client:
            client.init()
            ok, err = _advance_to_position(
                client,
                source,
                max_line=args.line,
                header_only=(args.line is None),
            )
            if not ok:
                print(f"ERROR advancing file: {err}", file=sys.stderr)
                return 1

            goal_ctx = ""
            if args.line is not None:
                ok_g, goals, _ = client.goal()
                if ok_g and goals:
                    goal_ctx = format_goals(goals[:1])

            ok_q, notices, err_q = client.query(cmd_text)
            if not ok_q:
                print(f"QUERY ERROR: {err_q}", file=sys.stderr)
                return 1

            excluded = () if args.include_stdlib else DEFAULT_EXCLUDED_PREFIXES
            reduced = reduce_query_output(
                notices,
                query_text=cmd_text,
                goal_context=goal_ctx,
                max_chars=args.max_chars,
                max_entries=args.max_entries,
                exclude_prefixes=excluded,
            )
            print(reduced.text)
            return 0
    except CoqSessionDesync as exc:
        print(f"SESSION DESYNC: {exc}", file=sys.stderr)
        return 3


def _cmd_goals(args: argparse.Namespace) -> int:
    workspace = Path(args.workspace).resolve()
    v_file = (workspace / args.file).resolve() if not Path(args.file).is_absolute() else Path(args.file).resolve()
    if not v_file.is_file():
        print(f"ERROR: Rocq source file not found: {v_file}", file=sys.stderr)
        return 2

    if args.tactic:
        violations = check_tactic_safety(args.tactic, allow_admit=args.allow_admit)
        if violations:
            print(f"REJECTED UNSAFE TACTIC ({', '.join(violations)}): {args.tactic}", file=sys.stderr)
            return 2

    source = v_file.read_text(encoding="utf-8", errors="replace")
    loadpaths = discover_dune_loadpaths(workspace)

    try:
        with CoqIdeTopClient(loadpaths, topfile=v_file, timeout_sec=args.timeout) as client:
            client.init()
            ok, err = _advance_to_position(client, source, max_line=args.line, header_only=False)
            if not ok:
                print(f"ERROR advancing to line {args.line}: {err}", file=sys.stderr)
                return 1

            ok_g, before_goals, err_g = client.goal()
            if not ok_g:
                print(f"GOAL ERROR: {err_g}", file=sys.stderr)
                return 1

            if not args.tactic:
                print(format_goals(before_goals))
                return 0

            print("=== BEFORE TACTIC ===")
            print(format_goals(before_goals))
            wrapped = wrap_tactic_with_timeout(args.tactic, args.probe_timeout)
            ok_t, _, err_t = client.add(wrapped)
            if not ok_t:
                print(f"\n=== TACTIC FAILED ===\n{err_t}")
                return 1
            ok_st, err_st = client.status(force=True)
            if not ok_st:
                print(f"\n=== TACTIC FAILED ===\n{err_st}")
                return 1
            ok_g2, after_goals, err_g2 = client.goal()
            if not ok_g2:
                print(f"\n=== TACTIC FAILED ===\n{err_g2}")
                return 1
            print(f"\n=== AFTER TACTIC ({args.tactic.strip()}) ===")
            print(format_goals(after_goals))
            return 0
    except CoqSessionDesync as exc:
        print(f"SESSION DESYNC: {exc}", file=sys.stderr)
        return 3


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="rocq_query.py",
        description="Rocq 9.2 coqidetop query and subgoal-probing helper.",
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    p_q = sub.add_parser("query", help="Run Search/About/Print/Check/Locate with ResultReducer.")
    p_q.add_argument("--workspace", required=True)
    p_q.add_argument("--file", required=True)
    p_q.add_argument("--cmd", required=True)
    p_q.add_argument("--line", type=int, default=None)
    p_q.add_argument("--max-chars", type=int, default=1200)
    p_q.add_argument("--max-entries", type=int, default=15)
    p_q.add_argument("--include-stdlib", action="store_true")
    p_q.add_argument("--timeout", type=float, default=30.0)
    p_q.set_defaults(func=_cmd_query)

    p_g = sub.add_parser("goals", help="Inspect focused proof goals at line N (optionally probing a tactic).")
    p_g.add_argument("--workspace", required=True)
    p_g.add_argument("--file", required=True)
    p_g.add_argument("--line", type=int, required=True)
    p_g.add_argument("--tactic", default="")
    p_g.add_argument("--probe-timeout", type=int, default=5)
    p_g.add_argument("--allow-admit", action="store_true")
    p_g.add_argument("--timeout", type=float, default=30.0)
    p_g.set_defaults(func=_cmd_goals)

    parsed = parser.parse_args(argv)
    return int(parsed.func(parsed))


if __name__ == "__main__":
    raise SystemExit(main())
