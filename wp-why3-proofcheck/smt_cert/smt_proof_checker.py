"""Independent fail-closed proof certificate checkers for CVC5 ALF/CPC and Z3.

Validates SMT solver refutation certificates emitted on Frama-C WP ``.smt2`` VCs:
1. **CVC5 1.1.2 ALF/CPC checker** (``--produce-proofs --dump-proofs --proof-format-mode=alf --check-proofs``):
   - Verifies strict ``unsat`` verdict and rejects any ``(error ...)`` diagnostic.
   - Expands ``(define @tN () ...)`` abbreviations and validates scope discipline
     (``assume-push`` / ``step-pop`` balanced, zero unclosed scopes at conclusion).
   - Verifies DAG well-formedness: unique step/assume IDs, no forward/dangling/cyclic
     premise references, no references into popped scopes.
   - Verifies **exact assumption binding**: every top-level ``(assume @pN <formula>)``
     matches an assertion or ``define-fun`` definition from the input ``.smt2`` file
     (under alpha-canonicalization, ``let`` expansion, and ``(! :pattern)`` stripping).
   - Verifies final step explicitly derives ``false`` in the empty assumption scope.
   - Explicitly counts and categorizes syntactic steps, theory steps, and solver
     ``:rule trust`` steps (extracting the ``; trust <KIND>`` tag when present).

2. **Z3 4.13.3 S-expression proof checker** (``(set-option :produce-proofs true)`` + ``(get-proof)``):
   - Verifies strict ``unsat`` verdict and parses the ``(proof ...)`` DAG iteratively.
   - Expands ``let`` bindings (``@xN`` proof nodes, ``$xN`` formulas, ``?xN`` terms)
     without hitting Python's recursion limit.
   - Validates every proof rule against Z3's documented proof rule set, checks DAG
     integrity (no unbound IDs, no cycles), verifies every ``(asserted <F>)`` leaf
     matches an assertion in the input ``.smt2`` file, and verifies the root proof
     node derives ``false``.
   - Explicitly accounts for syntactic steps, rewrite/quantifier steps, and
     ``th-lemma`` theory steps (by theory name).
"""

from __future__ import annotations

import hashlib
import re
from collections import Counter
from dataclasses import dataclass, field
from typing import Any

from .sexpr import (
    SExpr,
    SExprAtom,
    SExprError,
    SExprList,
    atom_str,
    format_sexpr,
    is_atom,
    is_list,
    parse_sexprs,
)

# Known CVC5 ALF/CPC syntactic (purely structural/logical) rules
_CVC5_SYNTACTIC_RULES: frozenset[str] = frozenset(
    {
        "refl",
        "symm",
        "trans",
        "cong",
        "nary_cong",
        "ho_cong",
        "true_intro",
        "true_elim",
        "false_intro",
        "false_elim",
        "ho_app_encode",
        "split",
        "eq_resolve",
        "modus_ponens",
        "not_not_elim",
        "contra",
        "and_elim",
        "and_intro",
        "not_or_elim",
        "implies_elim",
        "not_implies_elim1",
        "not_implies_elim2",
        "equiv_elim1",
        "equiv_elim2",
        "not_equiv_elim1",
        "not_equiv_elim2",
        "xor_elim1",
        "xor_elim2",
        "not_xor_elim1",
        "not_xor_elim2",
        "ite_elim1",
        "ite_elim2",
        "not_ite_elim1",
        "not_ite_elim2",
        "not_and",
        "cnf_and_neg",
        "cnf_and_pos",
        "cnf_or_neg",
        "cnf_or_pos",
        "cnf_implies_pos",
        "cnf_implies_neg1",
        "cnf_implies_neg2",
        "cnf_equiv_pos1",
        "cnf_equiv_pos2",
        "cnf_equiv_neg1",
        "cnf_equiv_neg2",
        "cnf_xor_pos1",
        "cnf_xor_pos2",
        "cnf_xor_neg1",
        "cnf_xor_neg2",
        "cnf_ite_pos1",
        "cnf_ite_pos2",
        "cnf_ite_pos3",
        "cnf_ite_neg1",
        "cnf_ite_neg2",
        "cnf_ite_neg3",
        "resolution",
        "chain_resolution",
        "chain_m_resolution",
        "factoring",
        "reordering",
        "scope",
        "process_scope",
        "evaluate",
        "distinct_values",
        "beta_reduce",
        "alpha_equiv",
        "ac_simp",
        "bool_double_not_elim",
        "ite_eq",
    }
)

# Known Z3 proof rules
_Z3_SYNTACTIC_RULES: frozenset[str] = frozenset(
    {
        "asserted",
        "hypothesis",
        "mp",
        "mp~",
        "unit-resolution",
        "hyper-resolve",
        "lemma",
        "def-axiom",
        "def-intro",
        "apply-def",
        "intro-def",
        "and-elim",
        "not-or-elim",
        "iff-true",
        "iff-false",
        "iff~",
        "commutativity",
        "symmetry",
        "symm",
        "trans",
        "trans*",
        "monotonicity",
        "reflexivity",
        "refl",
        "true-axiom",
        "distributivity",
        "cnf-and",
        "cnf-or",
        "clause-trail",
    }
)

_Z3_REWRITE_QUANT_RULES: frozenset[str] = frozenset(
    {
        "rewrite",
        "rewrite*",
        "nnf-pos",
        "nnf-neg",
        "elim-unused",
        "der",
        "pull-quant",
        "push-quant",
        "bind",
        "proof-bind",
        "quant-inst",
        "quant-intro",
        "sk",
        "push-quant*",
        "pull-quant*",
        "elim-unused*",
        "oeq-rewrite",
    }
)


@dataclass(frozen=True)
class SmtProofCheckResult:
    """Result of independently validating an SMT solver proof certificate."""

    ok: bool
    solver: str
    proof_format: str
    verdict: str
    certificate_sha256: str
    smt2_sha256: str
    total_steps: int = 0
    assumptions_checked: int = 0
    assumptions_matched: int = 0
    unmatched_assumptions: int = 0
    syntactic_steps: int = 0
    theory_steps: int = 0
    rewrite_quant_steps: int = 0
    trust_steps: int = 0
    trust_rule_breakdown: dict[str, int] = field(default_factory=dict)
    theory_breakdown: dict[str, int] = field(default_factory=dict)
    final_false_derived: bool = False
    errors: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "solver": self.solver,
            "proof_format": self.proof_format,
            "verdict": self.verdict,
            "certificate_sha256": self.certificate_sha256,
            "smt2_sha256": self.smt2_sha256,
            "total_steps": self.total_steps,
            "assumptions_checked": self.assumptions_checked,
            "assumptions_matched": self.assumptions_matched,
            "unmatched_assumptions": self.unmatched_assumptions,
            "syntactic_steps": self.syntactic_steps,
            "theory_steps": self.theory_steps,
            "rewrite_quant_steps": self.rewrite_quant_steps,
            "trust_steps": self.trust_steps,
            "trust_rule_breakdown": dict(self.trust_rule_breakdown),
            "theory_breakdown": dict(self.theory_breakdown),
            "final_false_derived": self.final_false_derived,
            "errors": list(self.errors),
        }


# ---------------------------------------------------------------------------
# Formula canonicalization for exact assumption binding
# ---------------------------------------------------------------------------


def _subst_sexpr(node: SExpr, env: dict[str, SExpr]) -> SExpr:
    """Substitute free atoms in ``node`` according to ``env`` (respecting binders)."""
    if not env:
        return node
    if isinstance(node, SExprAtom):
        return env.get(node.value, node)
    if len(node) == 0:
        return node

    head = node[0]
    if isinstance(head, SExprAtom) and head.value in ("forall", "exists", "lambda") and len(node) == 3:
        binders = node[1]
        if isinstance(binders, SExprList):
            bound = {b[0].value for b in binders if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom)}
            inner_env = {k: v for k, v in env.items() if k not in bound}
            return SExprList((head, binders, _subst_sexpr(node[2], inner_env)))

    if isinstance(head, SExprAtom) and head.value == "let" and len(node) == 3 and isinstance(node[1], SExprList):
        new_binds: list[SExpr] = []
        let_bound: set[str] = set()
        for b in node[1]:
            if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                bname = b[0].value
                let_bound.add(bname)
                new_binds.append(SExprList((b[0], _subst_sexpr(b[1], env))))
            else:
                new_binds.append(b)
        inner_env = {k: v for k, v in env.items() if k not in let_bound}
        return SExprList((head, SExprList(tuple(new_binds)), _subst_sexpr(node[2], inner_env)))

    return SExprList(tuple(_subst_sexpr(c, env) for c in node.items))


def _canonicalize_formula(
    node: SExpr,
    *,
    defs: dict[str, SExpr] | None = None,
    fun_defs: dict[str, tuple[tuple[str, ...], SExpr]] | None = None,
    alpha_env: dict[str, str] | None = None,
    depth: int = 0,
) -> SExpr:
    """Alpha-canonicalize an SMT2 formula for sound assumption matching.

    Normalizes:
    - ``(! body :pattern ... :qid ... :named ...)`` -> ``body``
    - ``(- 123)`` / ``(- 10.0)`` -> ``-123`` / ``-10.0``
    - ``(let ((x e)) body)`` -> substituted ``body``
    - ``(define @tN () e)`` abbreviations expanded when ``defs`` is supplied
    - Optional ``define-fun`` inlining when ``fun_defs`` is supplied
    - De Bruijn alpha-renaming of bound variables in ``forall`` / ``exists`` / ``lambda``
    - Numeric float/real equivalents like ``10.0`` vs ``(/ 10 1)`` kept consistent
    """
    a_env = alpha_env if alpha_env is not None else {}

    if isinstance(node, SExprAtom):
        v = node.value
        if v in a_env:
            return SExprAtom(a_env[v])
        if defs and v in defs:
            return _canonicalize_formula(defs[v], defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)
        # Normalize SMT-LIB2 binary/hex bitvector literals (#b0111 -> (_ bv7 4)) to match Z3/CVC5 ALF
        if v.startswith("#b") and len(v) > 2 and all(c in "01" for c in v[2:]):
            bits = v[2:]
            return SExprList((SExprAtom("_"), SExprAtom(f"bv{int(bits, 2)}"), SExprAtom(str(len(bits)))))
        if v.startswith("#x") and len(v) > 2:
            hx = v[2:]
            return SExprList((SExprAtom("_"), SExprAtom(f"bv{int(hx, 16)}"), SExprAtom(str(4 * len(hx)))))
        # Normalize decimal reals with trailing .0 (e.g. 0.0 / 10.0) consistently with rational 0/1
        if re.fullmatch(r"-?[0-9]+\.[0-9]+", v):
            from fractions import Fraction

            fr = Fraction(v)
            if fr.denominator == 1:
                return SExprAtom(f"{fr.numerator}.0")
        return node

    if len(node) == 0:
        return node

    head = node[0]
    if isinstance(head, SExprAtom):
        h = head.value

        # Strip (! term :pattern ... :qid ... :named ...)
        if h == "!" and len(node) >= 2:
            return _canonicalize_formula(node[1], defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)

        # Normalize unary negation on numeric literal: (- 100) -> -100, (- 10.0) -> -10.0
        if h == "-" and len(node) == 2 and isinstance(node[1], SExprAtom):
            num = node[1].value
            if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", num):
                return SExprAtom(f"-{num}")

        # Expand let bindings
        if h == "let" and len(node) == 3 and isinstance(node[1], SExprList):
            let_map: dict[str, SExpr] = {}
            for b in node[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    bname = b[0].value
                    let_map[bname] = _canonicalize_formula(
                        b[1], defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth
                    )
            expanded_body = _subst_sexpr(node[2], let_map)
            return _canonicalize_formula(expanded_body, defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)

        # Alpha-rename bound variables in forall / exists / lambda
        if h in ("forall", "exists", "lambda") and len(node) == 3 and isinstance(node[1], SExprList):
            new_a_env = dict(a_env)
            new_binders: list[SExpr] = []
            cur_d = depth
            for b in node[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    orig = b[0].value
                    canon_v = f"$bv{cur_d}"
                    cur_d += 1
                    new_a_env[orig] = canon_v
                    canon_sort = _canonicalize_formula(b[1], defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)
                    new_binders.append(SExprList((SExprAtom(canon_v), canon_sort)))
                else:
                    new_binders.append(b)
            canon_body = _canonicalize_formula(node[2], defs=defs, fun_defs=fun_defs, alpha_env=new_a_env, depth=cur_d)
            return SExprList((head, SExprList(tuple(new_binders)), canon_body))

        # Normalize (fp.to_real ...) / CVC5 ALF @list / etc., or inline define-fun
        if fun_defs and h in fun_defs:
            params, fbody = fun_defs[h]
            if len(params) == len(node) - 1:
                canon_args = [
                    _canonicalize_formula(a, defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)
                    for a in node.items[1:]
                ]
                sub = dict(zip(params, canon_args, strict=True))
                inlined = _subst_sexpr(fbody, sub)
                return _canonicalize_formula(inlined, defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth)

    return SExprList(
        tuple(_canonicalize_formula(c, defs=defs, fun_defs=fun_defs, alpha_env=a_env, depth=depth) for c in node.items)
    )


def _flatten_and_args(args: list[SExpr]) -> list[SExpr]:
    out: list[SExpr] = []
    for a in args:
        if is_list(a, "and") and len(a) >= 2:
            out.extend(_flatten_and_args(list(a.items[1:])))
        else:
            out.append(a)
    return out


def _uncurry_implies(node: SExpr) -> SExpr:
    """Normalize logically equivalent curried implications ``(=> A (=> B C))`` <-> ``(=> (and A B) C)``."""
    if not isinstance(node, SExprList) or len(node) == 0:
        return node
    head = node[0]
    if isinstance(head, SExprAtom) and head.value == "=>" and len(node) >= 3:
        prems: list[SExpr] = []
        cur: SExpr = node
        while is_list(cur, "=>") and len(cur) >= 3:
            for p in cur.items[1:-1]:
                prems.append(_uncurry_implies(p))
            cur = cur.items[-1]
        concl = _uncurry_implies(cur)
        flat_prems = _flatten_and_args(prems)
        if len(flat_prems) == 1:
            return SExprList((SExprAtom("=>"), flat_prems[0], concl))
        return SExprList((SExprAtom("=>"), SExprList((SExprAtom("and"), *flat_prems)), concl))
    if isinstance(head, SExprAtom) and head.value == "and" and len(node) >= 2:
        flat = _flatten_and_args([_uncurry_implies(c) for c in node.items[1:]])
        if len(flat) == 1:
            return flat[0]
        return SExprList((SExprAtom("and"), *flat))
    return SExprList(tuple(_uncurry_implies(c) for c in node.items))


def _strip_var_sorts_signature(node: SExpr) -> str:
    """Produce a canonical structural signature for sound assumption matching."""
    return _normalize_sort_aliases(format_sexpr(_uncurry_implies(node)))


def _normalize_sort_aliases(text: str) -> str:
    """Normalize equivalent SMT-LIB2 standard sort aliases (e.g. Float64 <-> (_ FloatingPoint 11 53))."""
    text = text.replace("(_ FloatingPoint 8 24)", "Float32")
    text = text.replace("(_ FloatingPoint 11 53)", "Float64")
    # Normalize `(- x)` vs `(- 0 x)`? No, keep strict! Only normalize standard sort aliases.
    return text


def extract_smt2_assertions(smt2_text: str) -> tuple[set[str], dict[str, tuple[tuple[str, ...], SExpr]]]:
    """Extract canonicalized assertion signatures and ``define-fun`` maps from an ``.smt2`` file.

    Returns ``(valid_assumption_signatures, define_fun_map)``.
    Includes:
    - Exact canonicalized form of every ``(assert F)``
    - ``define-fun``-expanded canonicalized form of every ``(assert F)`` (for Z3)
    - Exact defining equation ``(= f (lambda (params) body))`` for every ``(define-fun f ...)`` (for CVC5 ALF)
    """
    exprs = parse_sexprs(smt2_text)
    fun_defs: dict[str, tuple[tuple[str, ...], SExpr]] = {}
    raw_asserts: list[SExpr] = []
    signatures: set[str] = set()

    for cmd in exprs:
        if (
            is_list(cmd, "define-fun")
            and len(cmd) == 5
            and isinstance(cmd[1], SExprAtom)
            and isinstance(cmd[2], SExprList)
        ):
            fname = cmd[1].value
            params = tuple(atom_str(p[0]) for p in cmd[2] if isinstance(p, SExprList) and len(p) == 2)
            body = cmd[4]
            fun_defs[fname] = (params, body)
            # Register defining equation `(= fname (lambda (params...) body))` as valid defining assumption
            if len(cmd[2]) > 0:
                lam = SExprList((SExprAtom("lambda"), cmd[2], body))
                def_eq = SExprList((SExprAtom("="), SExprAtom(fname), lam))
                signatures.add(_strip_var_sorts_signature(_canonicalize_formula(def_eq)))
                signatures.add(_strip_var_sorts_signature(_canonicalize_formula(def_eq, fun_defs=fun_defs)))
            else:
                def_eq = SExprList((SExprAtom("="), SExprAtom(fname), body))
                signatures.add(_strip_var_sorts_signature(_canonicalize_formula(def_eq)))
        elif is_list(cmd, "assert") and len(cmd) == 2:
            raw_asserts.append(cmd[1])

    for a in raw_asserts:
        c_raw = _canonicalize_formula(a)
        signatures.add(_strip_var_sorts_signature(c_raw))
        if fun_defs:
            c_exp = _canonicalize_formula(a, fun_defs=fun_defs)
            signatures.add(_strip_var_sorts_signature(c_exp))

    return signatures, fun_defs


# ---------------------------------------------------------------------------
# CVC5 1.1.2 ALF/CPC Proof Certificate Checker
# ---------------------------------------------------------------------------


def _extract_cvc5_trust_comments(proof_text: str) -> dict[str, str]:
    """Map ``@pN`` step IDs to preceding ``; trust <KIND>`` comment labels if present."""
    trust_map: dict[str, str] = {}
    pending_kind: str | None = None
    step_re = re.compile(r"^\s*\(step(?:-pop)?\s+(@p\d+)\b")
    for line in proof_text.splitlines():
        s = line.strip()
        if s.startswith("; trust "):
            pending_kind = s[len("; trust ") :].strip()
        elif s.startswith(";"):
            continue
        else:
            m = step_re.match(line)
            if m and pending_kind is not None:
                trust_map[m.group(1)] = pending_kind
            if s:
                pending_kind = None
    return trust_map


def _parse_step_kv(step_expr: SExprList) -> tuple[str, SExpr | None, str, list[str], list[SExpr]]:
    """Parse ``(step[-pop] @id [conclusion] :rule R [:premises (...)] [:args (...)])``."""
    if len(step_expr) < 4:
        raise SExprError(f"Malformed ALF step (too short): {format_sexpr(step_expr)[:120]}")
    step_id = atom_str(step_expr[1])
    idx = 2
    conclusion: SExpr | None = None
    if idx < len(step_expr):
        cand = step_expr[idx]
        if not (isinstance(cand, SExprAtom) and cand.value.startswith(":")):
            conclusion = cand
            idx += 1

    rule_name: str | None = None
    premises: list[str] = []
    args: list[SExpr] = []

    while idx < len(step_expr):
        kw = atom_str(step_expr[idx])
        if idx + 1 >= len(step_expr):
            raise SExprError(f"Missing value after keyword {kw} in step {step_id}")
        val = step_expr[idx + 1]
        idx += 2
        if kw == ":rule":
            rule_name = atom_str(val)
        elif kw == ":premises":
            if not isinstance(val, SExprList):
                raise SExprError(f":premises must be a list in step {step_id}")
            premises = [atom_str(p) for p in val.items]
        elif kw == ":args":
            if not isinstance(val, SExprList):
                raise SExprError(f":args must be a list in step {step_id}")
            args = list(val.items)
        else:
            raise SExprError(f"Unknown keyword {kw!r} in ALF step {step_id}")

    if rule_name is None:
        raise SExprError(f"ALF step {step_id} missing required :rule")
    return step_id, conclusion, rule_name, premises, args


def check_cvc5_alf_proof(
    proof_text: str,
    smt2_text: str,
) -> SmtProofCheckResult:
    """Independently parse and DAG-check a CVC5 1.1.2 ALF/CPC proof certificate.

    Fail-closed on:
    - non-``unsat`` verdict or ``(error ...)`` responses
    - malformed S-expressions or empty proof
    - duplicate step/assume IDs, dangling or out-of-scope premise references
    - unbalanced ``assume-push`` / ``step-pop`` scopes
    - ANY top-level ``(assume @pN F)`` not bound to an input ``.smt2`` assertion or ``define-fun``
    - missing final ``false`` derivation in the empty assumption scope
    """
    cert_sha = hashlib.sha256(proof_text.encode("utf-8")).hexdigest()
    smt2_sha = hashlib.sha256(smt2_text.encode("utf-8")).hexdigest()
    errors: list[str] = []

    non_empty_lines = [ln.strip() for ln in proof_text.splitlines() if ln.strip() and not ln.strip().startswith(";")]
    if not non_empty_lines:
        return SmtProofCheckResult(
            ok=False,
            solver="cvc5",
            proof_format="alf_cpc",
            verdict="empty",
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=("empty_proof_output",),
        )

    verdict = non_empty_lines[0]
    if verdict != "unsat":
        return SmtProofCheckResult(
            ok=False,
            solver="cvc5",
            proof_format="alf_cpc",
            verdict=verdict,
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=(f"non_unsat_verdict:{verdict}",),
        )

    # Strip the leading verdict line before S-expression parsing
    first_idx = proof_text.find("unsat")
    body_text = proof_text[first_idx + len("unsat") :]

    try:
        smt2_sigs, smt2_fun_defs = extract_smt2_assertions(smt2_text)
        commands = parse_sexprs(body_text)
    except SExprError as exc:
        return SmtProofCheckResult(
            ok=False,
            solver="cvc5",
            proof_format="alf_cpc",
            verdict=verdict,
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=(f"sexpr_parse_error:{exc}",),
        )

    trust_comments = _extract_cvc5_trust_comments(proof_text)
    defs: dict[str, SExpr] = {}
    # Natural-deduction open assumption dependency map: id -> frozenset of pushed formula sigs
    open_deps: dict[str, frozenset[str]] = {}
    # Track IDs defined as top-level `assume` (never allowed to be duplicated)
    assume_ids: set[str] = set()
    # Active `assume-push` scope stack (stores canonicalized pushed formula signatures)
    scope_stack: list[str] = []

    assumptions_checked = 0
    assumptions_matched = 0
    unmatched_assumptions = 0
    total_steps = 0
    syntactic_steps = 0
    theory_steps = 0
    trust_steps = 0
    trust_counts: Counter[str] = Counter()
    theory_counts: Counter[str] = Counter()
    final_false_derived = False
    last_step_conclusion_false = False
    last_step_scope_depth = -1
    last_step_open_deps: frozenset[str] = frozenset()

    for cmd in commands:
        if not isinstance(cmd, SExprList) or len(cmd) == 0:
            errors.append(f"unexpected_top_level_atom:{cmd}")
            continue
        head = atom_str(cmd[0]) if isinstance(cmd[0], SExprAtom) else ""

        if head == "error":
            errors.append(f"solver_error_in_certificate:{format_sexpr(cmd)}")
            continue

        if head in (
            "declare-const",
            "declare-fun",
            "declare-var",
            "declare-sort",
            "declare-datatypes",
            "declare-parameterized-const",
            "declare-datatype",
            "define-fun",
        ):
            continue

        if head == "define":
            if len(cmd) != 4 or not isinstance(cmd[1], SExprAtom):
                errors.append(f"malformed_define:{format_sexpr(cmd)[:100]}")
                continue
            defs[cmd[1].value] = cmd[3]
            continue

        if head == "assume":
            if len(cmd) != 3 or not isinstance(cmd[1], SExprAtom):
                errors.append(f"malformed_assume:{format_sexpr(cmd)[:100]}")
                continue
            aid = cmd[1].value
            if aid in assume_ids:
                errors.append(f"duplicate_assume_id:{aid}")
                continue
            assume_ids.add(aid)
            open_deps[aid] = frozenset()

            # Top-level assumptions MUST match input SMT2 assertions / define-fun defs
            assumptions_checked += 1
            canon_raw = _strip_var_sorts_signature(_canonicalize_formula(cmd[2], defs=defs))
            canon_exp = _strip_var_sorts_signature(_canonicalize_formula(cmd[2], defs=defs, fun_defs=smt2_fun_defs))
            if canon_raw in smt2_sigs or canon_exp in smt2_sigs:
                assumptions_matched += 1
            else:
                unmatched_assumptions += 1
                errors.append(f"forged_or_unmatched_assumption:{aid}")
            continue

        if head == "assume-push":
            if len(cmd) != 3 or not isinstance(cmd[1], SExprAtom):
                errors.append(f"malformed_assume_push:{format_sexpr(cmd)[:100]}")
                continue
            aid = cmd[1].value
            pushed_sig = _strip_var_sorts_signature(_canonicalize_formula(cmd[2], defs=defs))
            open_deps[aid] = frozenset({pushed_sig})
            scope_stack.append(pushed_sig)
            continue

        if head in ("step", "step-pop"):
            try:
                step_id, conclusion, rule_name, premises, args = _parse_step_kv(cmd)
            except SExprError as exc:
                errors.append(f"malformed_step:{exc}")
                continue

            # Validate all premises were already defined earlier in the DAG (strict acyclicity)
            # AND any open assumption dependencies they carry are currently active on scope_stack.
            active_set = set(scope_stack)
            combined_deps: set[str] = set()
            for p in premises:
                if p not in open_deps:
                    errors.append(f"dangling_or_forward_premise:{step_id}->{p}")
                else:
                    p_deps = open_deps[p]
                    leaked = p_deps - active_set
                    if leaked:
                        errors.append(f"out_of_scope_assumption_leak:{step_id}->{p}")
                    combined_deps.update(p_deps)

            if head == "step-pop":
                if not scope_stack:
                    errors.append(f"scope_underflow_on_step_pop:{step_id}")
                else:
                    popped_sig = scope_stack.pop()
                    combined_deps.discard(popped_sig)

            open_deps[step_id] = frozenset(combined_deps)
            total_steps += 1

            # Classify rule
            if rule_name == "trust":
                trust_steps += 1
                t_kind = trust_comments.get(step_id, "UNLABELED_TRUST")
                trust_counts[t_kind] += 1
            elif rule_name in _CVC5_SYNTACTIC_RULES:
                syntactic_steps += 1
            else:
                theory_steps += 1
                theory_counts[rule_name] += 1

            # Check if this step derives `false`
            is_false = conclusion is not None and is_atom(conclusion, "false")
            last_step_conclusion_false = is_false
            last_step_scope_depth = len(scope_stack)
            last_step_open_deps = open_deps[step_id]
            continue

        errors.append(f"unknown_alf_command:{head}")

    if total_steps == 0:
        errors.append("empty_proof_zero_steps")
    if scope_stack:
        errors.append(f"unclosed_assume_push_scopes:{len(scope_stack)}")
    if not last_step_conclusion_false or last_step_scope_depth != 0 or len(last_step_open_deps) != 0:
        errors.append("missing_final_false_in_empty_scope")
    else:
        final_false_derived = True

    ok = len(errors) == 0 and final_false_derived and unmatched_assumptions == 0
    return SmtProofCheckResult(
        ok=ok,
        solver="cvc5",
        proof_format="alf_cpc",
        verdict=verdict,
        certificate_sha256=cert_sha,
        smt2_sha256=smt2_sha,
        total_steps=total_steps,
        assumptions_checked=assumptions_checked,
        assumptions_matched=assumptions_matched,
        unmatched_assumptions=unmatched_assumptions,
        syntactic_steps=syntactic_steps,
        theory_steps=theory_steps,
        trust_steps=trust_steps,
        trust_rule_breakdown=dict(trust_counts),
        theory_breakdown=dict(theory_counts),
        final_false_derived=final_false_derived,
        errors=tuple(errors[:25]),
    )


# ---------------------------------------------------------------------------
# Z3 4.13.3 S-Expression Proof Tree Checker
# ---------------------------------------------------------------------------


def _locate_z3_proof_root(exprs: list[SExpr]) -> SExpr | None:
    """Locate the ``(proof <node>)`` term inside Z3's ``(get-proof)`` output."""
    for expr in exprs:
        if is_list(expr, "proof") and len(expr) == 2:
            return expr[1]
        if isinstance(expr, SExprList):
            for child in expr.items:
                if is_list(child, "proof") and len(child) == 2:
                    return child[1]
    return None


def _expand_z3_term_iter(node: SExpr, term_env: dict[str, SExpr], memo: dict[str, SExpr] | None = None) -> SExpr:
    """Iteratively expand Z3 ``$xN`` and ``?xN`` let-bindings with DAG memoization, respecting inner binders."""
    cache = memo if memo is not None else {}
    # Stack ops:
    # - ("lit", expr) -> push expr verbatim (never expand binder names)
    # - ("store", key) -> cache[key] = results[-1]
    # - ("build", k) -> pop k results into an SExprList
    # - ("expand", expr, shadowed) -> expand expr skipping binder names in shadowed
    stack: list[tuple[Any, ...]] = [("expand", node, frozenset())]
    results: list[SExpr] = []
    while stack:
        op = stack.pop()
        tag = op[0]
        if tag == "lit":
            results.append(op[1])
            continue
        if tag == "store":
            cache[op[1]] = results[-1]
            continue
        if tag == "build":
            k: int = op[1]
            children = tuple(results[-k:]) if k > 0 else ()
            if k > 0:
                del results[-k:]
            results.append(SExprList(children))
            continue

        cur: SExpr = op[1]
        shadowed: frozenset[str] = op[2]
        if isinstance(cur, SExprAtom):
            if cur.value in shadowed:
                results.append(cur)
            elif cur.value in cache:
                results.append(cache[cur.value])
            elif cur.value in term_env:
                stack.append(("store", cur.value))
                stack.append(("expand", term_env[cur.value], frozenset()))
            else:
                results.append(cur)
            continue

        if (
            len(cur) == 3
            and isinstance(cur[0], SExprAtom)
            and cur[0].value in ("let", "forall", "exists", "lambda")
            and isinstance(cur[1], SExprList)
        ):
            bound_names = {
                b[0].value for b in cur[1] if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom)
            }
            inner_shadowed = shadowed | bound_names
            stack.append(("build", 3))
            stack.append(("expand", cur[2], inner_shadowed))
            stack.append(("build", len(cur[1].items)))
            for b in reversed(cur[1].items):
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    stack.append(("build", 2))
                    stack.append(("expand", b[1], shadowed))
                    stack.append(("lit", b[0]))
                else:
                    stack.append(("expand", b, shadowed))
            stack.append(("lit", cur[0]))
            continue

        stack.append(("build", len(cur.items)))
        for child in reversed(cur.items):
            stack.append(("expand", child, shadowed))
    return results[0]


def check_z3_proof(
    proof_text: str,
    smt2_text: str,
) -> SmtProofCheckResult:
    """Independently parse and DAG-check a Z3 4.13.3 ``(get-proof)`` certificate.

    Fail-closed on:
    - non-``unsat`` verdict or ``(error ...)`` responses
    - missing ``(proof ...)`` root
    - unbound ``@xN`` / ``$xN`` / ``?xN`` let references
    - unknown proof rule names
    - ANY ``(asserted F)`` leaf not bound to an assertion in the input ``.smt2`` file
    - root proof node not deriving ``false``
    """
    cert_sha = hashlib.sha256(proof_text.encode("utf-8")).hexdigest()
    smt2_sha = hashlib.sha256(smt2_text.encode("utf-8")).hexdigest()
    errors: list[str] = []

    non_empty_lines = [ln.strip() for ln in proof_text.splitlines() if ln.strip() and not ln.strip().startswith(";")]
    if not non_empty_lines:
        return SmtProofCheckResult(
            ok=False,
            solver="z3",
            proof_format="z3_sexpr",
            verdict="empty",
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=("empty_proof_output",),
        )

    verdict = non_empty_lines[0]
    if verdict != "unsat":
        return SmtProofCheckResult(
            ok=False,
            solver="z3",
            proof_format="z3_sexpr",
            verdict=verdict,
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=(f"non_unsat_verdict:{verdict}",),
        )

    first_idx = proof_text.find("unsat")
    body_text = proof_text[first_idx + len("unsat") :]

    try:
        smt2_sigs, smt2_fun_defs = extract_smt2_assertions(smt2_text)
        exprs = parse_sexprs(body_text)
    except SExprError as exc:
        return SmtProofCheckResult(
            ok=False,
            solver="z3",
            proof_format="z3_sexpr",
            verdict=verdict,
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=(f"sexpr_parse_error:{exc}",),
        )

    for e in exprs:
        if is_list(e, "error"):
            errors.append(f"solver_error_in_certificate:{format_sexpr(e)}")

    root = _locate_z3_proof_root(exprs)
    if root is None:
        return SmtProofCheckResult(
            ok=False,
            solver="z3",
            proof_format="z3_sexpr",
            verdict=verdict,
            certificate_sha256=cert_sha,
            smt2_sha256=smt2_sha,
            errors=tuple(errors + ["missing_z3_proof_root"]),
        )

    # Unwrap outer linear `(let ((k v)) body)` chain iteratively (Z3 emits DAGs as a spine of lets)
    term_env: dict[str, SExpr] = {}
    proof_env: dict[str, SExpr] = {}
    proof_conclusions: dict[str, SExpr] = {}
    proof_open_hyps: dict[str, frozenset[str]] = {}

    total_steps = 0
    syntactic_steps = 0
    rewrite_quant_steps = 0
    theory_steps = 0
    trust_steps = 0
    theory_counts: Counter[str] = Counter()
    assumptions_checked = 0
    assumptions_matched = 0
    unmatched_assumptions = 0

    def validate_proof_expr(pnode: SExpr) -> tuple[SExpr | None, frozenset[str]]:
        """Iteratively validate a Z3 proof node; return ``(conclusion_sexpr, open_hypotheses)``."""
        nonlocal total_steps, syntactic_steps, rewrite_quant_steps, theory_steps, trust_steps
        nonlocal assumptions_checked, assumptions_matched, unmatched_assumptions

        work: list[tuple[SExpr, bool]] = [(pnode, False)]
        result_stack: list[tuple[SExpr | None, frozenset[str]]] = []

        while work:
            cur, processed = work.pop()
            if isinstance(cur, SExprAtom):
                if cur.value in proof_conclusions:
                    result_stack.append((proof_conclusions[cur.value], proof_open_hyps[cur.value]))
                else:
                    errors.append(f"unbound_z3_proof_ref:{cur.value}")
                    result_stack.append((None, frozenset()))
                continue

            if len(cur) == 0:
                errors.append("empty_z3_proof_node")
                result_stack.append((None, frozenset()))
                continue

            # Inline let inside proof expression
            if is_list(cur, "let") and len(cur) == 3 and isinstance(cur[1], SExprList):
                for b in cur[1]:
                    if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                        bname = b[0].value
                        if bname.startswith("@"):
                            c_sub, h_sub = validate_proof_expr(b[1])
                            proof_env[bname] = b[1]
                            if c_sub is not None:
                                proof_conclusions[bname] = c_sub
                                proof_open_hyps[bname] = h_sub
                        else:
                            term_env[bname] = b[1]
                work.append((cur[2], False))
                continue

            head = cur[0]
            rule_name = ""
            theory_name = ""
            if isinstance(head, SExprAtom):
                rule_name = head.value
            elif is_list(head, "_") and len(head) >= 2 and isinstance(head[1], SExprAtom):
                rule_name = head[1].value
                if rule_name == "th-lemma" and len(head) >= 3 and isinstance(head[2], SExprAtom):
                    theory_name = head[2].value
            else:
                errors.append(f"malformed_z3_proof_rule:{format_sexpr(head)[:80]}")
                result_stack.append((None, frozenset()))
                continue

            if not processed:
                if rule_name == "asserted":
                    if len(cur) != 2:
                        errors.append("malformed_z3_asserted")
                        result_stack.append((None, frozenset()))
                        continue
                    total_steps += 1
                    syntactic_steps += 1
                    assumptions_checked += 1
                    expanded = _expand_z3_term_iter(cur[1], term_env)
                    c_raw = _strip_var_sorts_signature(_canonicalize_formula(expanded))
                    c_exp = _strip_var_sorts_signature(_canonicalize_formula(expanded, fun_defs=smt2_fun_defs))
                    if c_raw in smt2_sigs or c_exp in smt2_sigs:
                        assumptions_matched += 1
                    else:
                        unmatched_assumptions += 1
                        errors.append(f"forged_or_unmatched_z3_asserted:{c_raw[:120]}")
                    result_stack.append((cur[1], frozenset()))
                    continue

                if rule_name == "hypothesis":
                    if len(cur) != 2:
                        errors.append("malformed_z3_hypothesis")
                        result_stack.append((None, frozenset()))
                        continue
                    total_steps += 1
                    syntactic_steps += 1
                    hyp_sig = format_sexpr(cur[1])
                    result_stack.append((cur[1], frozenset({hyp_sig})))
                    continue

                if rule_name in ("th-lemma", "farkas"):
                    if len(cur) < 2:
                        errors.append("malformed_z3_th_lemma")
                        result_stack.append((None, frozenset()))
                        continue
                    total_steps += 1
                    theory_steps += 1
                    tlabel = theory_name or rule_name
                    theory_counts[tlabel] += 1
                    work.append((cur, True))
                    for prem in reversed(cur.items[1:-1]):
                        work.append((prem, False))
                    continue

                if rule_name in _Z3_SYNTACTIC_RULES:
                    total_steps += 1
                    syntactic_steps += 1
                    if rule_name in (
                        "def-axiom",
                        "reflexivity",
                        "refl",
                        "true-axiom",
                        "commutativity",
                        "def-intro",
                        "distributivity",
                    ):
                        result_stack.append((cur[-1], frozenset()))
                        continue
                    work.append((cur, True))
                    for prem in reversed(cur.items[1:-1]):
                        work.append((prem, False))
                    continue

                if rule_name in _Z3_REWRITE_QUANT_RULES:
                    total_steps += 1
                    rewrite_quant_steps += 1
                    if len(cur) == 2 and rule_name in (
                        "rewrite",
                        "rewrite*",
                        "sk",
                        "quant-inst",
                        "der",
                        "elim-unused",
                        "pull-quant",
                        "push-quant",
                        "oeq-rewrite",
                    ):
                        result_stack.append((cur[-1], frozenset()))
                        continue
                    work.append((cur, True))
                    for prem in reversed(cur.items[1:-1]):
                        work.append((prem, False))
                    continue

                errors.append(f"unknown_z3_proof_rule:{rule_name}")
                result_stack.append((None, frozenset()))
            else:
                n_prems = max(0, len(cur.items) - 2)
                merged_hyps: set[str] = set()
                if n_prems > 0:
                    for _, hset in result_stack[-n_prems:]:
                        merged_hyps.update(hset)
                    del result_stack[-n_prems:]
                # `(lemma subproof concl)` discharges hypotheses of `subproof`
                if rule_name == "lemma":
                    merged_hyps.clear()
                result_stack.append((cur[-1], frozenset(merged_hyps)))

        return result_stack[-1] if result_stack else (None, frozenset())

    # Iteratively peel outer `(let ...)` bindings along the Z3 proof DAG spine
    cur_node = root
    while is_list(cur_node, "let") and len(cur_node) == 3 and isinstance(cur_node[1], SExprList):
        for binding in cur_node[1]:
            if not isinstance(binding, SExprList) or len(binding) != 2 or not isinstance(binding[0], SExprAtom):
                errors.append(f"malformed_z3_let_binding:{format_sexpr(binding)[:80]}")
                continue
            bname = binding[0].value
            bval = binding[1]
            if bname.startswith("@"):
                if bname in proof_env:
                    errors.append(f"duplicate_z3_proof_id:{bname}")
                concl, open_h = validate_proof_expr(bval)
                proof_env[bname] = bval
                if concl is not None:
                    proof_conclusions[bname] = concl
                    proof_open_hyps[bname] = open_h
            else:
                term_env[bname] = bval
        cur_node = cur_node[2]

    root_concl, root_open_hyps = validate_proof_expr(cur_node)
    final_false_derived = False
    if root_open_hyps:
        errors.append(f"z3_undischarged_hypotheses_at_root:{len(root_open_hyps)}")
    if root_concl is not None:
        expanded_root = _expand_z3_term_iter(root_concl, term_env)
        if is_atom(expanded_root, "false"):
            final_false_derived = True
        else:
            errors.append(f"z3_root_conclusion_not_false:{format_sexpr(expanded_root)[:80]}")
    else:
        errors.append("z3_root_conclusion_missing")

    if total_steps == 0:
        errors.append("empty_z3_proof_zero_steps")

    ok = len(errors) == 0 and final_false_derived and unmatched_assumptions == 0
    return SmtProofCheckResult(
        ok=ok,
        solver="z3",
        proof_format="z3_sexpr",
        verdict=verdict,
        certificate_sha256=cert_sha,
        smt2_sha256=smt2_sha,
        total_steps=total_steps,
        assumptions_checked=assumptions_checked,
        assumptions_matched=assumptions_matched,
        unmatched_assumptions=unmatched_assumptions,
        syntactic_steps=syntactic_steps,
        theory_steps=theory_steps,
        rewrite_quant_steps=rewrite_quant_steps,
        trust_steps=trust_steps,
        theory_breakdown=dict(theory_counts),
        final_false_derived=final_false_derived,
        errors=tuple(errors[:25]),
    )
