"""Unit, performance, zero-false-positive, and cross-file training tests for strategy selection."""

from __future__ import annotations

import json
import statistics
import sys
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from smt_cert.strategy_selector import (  # noqa: E402
    DEFAULT_MODEL_PATH,
    TIER1_STRATEGIES,
    TIER2_STRATEGIES,
    VALID_POLICIES,
    StrategyDecision,
    StrategyStep,
    evaluate_decision_tree,
    select_strategy,
)
from smt_cert.vc_features import (  # noqa: E402
    VcFeatures,
    detect_static_tier1_blocker,
    extract_vc_features,
)
from smt_cert.vc_to_rocq import translate_smt2_vc_to_rocq  # noqa: E402
from tools.train_strategy_selector import (  # noqa: E402
    _derive_oracle_label,
    build_model_payload,
    evaluate_ab_policies,
    group_kfold_splits,
    train_decision_tree,
)
from tools.train_strategy_selector import (  # noqa: E402
    main as train_main,
)

# ---------------------------------------------------------------------------
# Representative SMT-LIB2 VC Fixtures
# ---------------------------------------------------------------------------

_LARGE_PREAMBLE = "\n".join(
    [
        "(set-logic ALL)",
        "(declare-sort addr 0)",
        "(declare-fun base (addr) Int)",
        "(declare-fun offset (addr) Int)",
        "(declare-fun shift (addr Int) addr)",
        "(declare-fun region (Int) Int)",
        "(declare-fun linked ((Array Int Int)) Bool)",
        *[f"(declare-fun dummy_decl_{i} (Int) Int)" for i in range(120)],
        *[f"(assert (forall ((k Int)) (= (+ k {i}) (+ {i} k))))" for i in range(120)],
    ]
)

VC_LIA = (
    _LARGE_PREAMBLE
    + """
;; Goal "wp"
(assert
  (not
    (forall ((x Int) (y Int))
      (=> (is_sint32 x)
        (=> (is_sint32 y)
          (=> (<= 0 x) (<= 0 (+ x 1))))))))
(check-sat)
"""
)

VC_CDIV = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (b Int))
      (let ((q (div1 a b)))
        (=> (and (<= 0 a) (< 0 b) (is_sint32 a) (is_sint32 b))
            (<= 0 q))))))
(check-sat)
"""

VC_NONLINEAR_MUL = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (b Int))
      (=> (and (<= 0 a) (<= 0 b))
          (<= 0 (* a b))))))
(check-sat)
"""

VC_CBITS = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int))
      (let ((m (land 255 x)))
        (=> (is_uint32 x)
            (and (<= 0 m) (<= m 255)))))))
(check-sat)
"""

VC_CFLOAT = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((f Float32))
      (=> (fp.isFinite32 f)
          (fp.isFinite32 (fp #b0 #b01111111 #b00000000000000000000000))))))
(check-sat)
"""

VC_CMATH = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((r Real) (x Int))
      (=> (and (<= 0.0 r) (<= 0 x))
          (<= 0.0 (+ r (/ (to_real x) 2.0)))))))
(check-sat)
"""

VC_MEMORY = """\
(set-logic ALL)
(declare-fun memcpy2 ((Array addr Int) addr (Array addr Int) addr Int) (Array addr Int))
(declare-fun eqmem2 ((Array addr Int) (Array addr Int) addr Int) Bool)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (a addr) (b addr) (i Int))
      (=> (and (separated a 4 b 4) (<= 0 i) (< i 4))
          (= (select (store m (shift a i) 7) (shift b i))
             (select m (shift b i)))))))
(check-sat)
"""

VC_MEMORY_LARGE = (
    "(set-logic ALL)\n"
    ';; Goal "wp"\n'
    "(assert\n"
    "  (not\n"
    "    (forall ((m (Array addr Int)) (a addr) (b addr) (i Int))\n"
    "      (=> (and " + " ".join(f"(= (select m (shift a {k})) (select m (shift a {k})))" for k in range(25)) + ")\n"
    "          (= (select (store m (shift a i) 7) (shift b i)) (select m (shift b i)))))))\n"
    "(check-sat)\n"
)

VC_MEMORY_CDIV = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (a addr) (x Int) (y Int))
      (=> (and (<= 0 x) (< 0 y))
          (= (select (store m a (div1 x y)) a) (div1 x y))))))
(check-sat)
"""

VC_MEMORY_NONLINEAR_MUL = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (a addr) (x Int) (y Int))
      (=> (and (<= 0 x) (<= 0 y))
          (<= 0 (select (store m a (* x y)) a))))))
(check-sat)
"""

VC_MEMORY_CBITS = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (a addr) (x Int))
      (=> (is_uint32 x)
          (<= 0 (select (store m a (land 255 x)) a))))))
(check-sat)
"""

VC_MEMORY_CFLOAT = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Float32)) (a addr) (f Float32))
      (=> (fp.isFinite32 f)
          (fp.isFinite32 (select (store m a f) a))))))
(check-sat)
"""

VC_MEMORY_CMATH = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Real)) (a addr) (r Real))
      (=> (<= 0.0 r)
          (<= 0.0 (select (store m a (/ r 2.0)) a))))))
(check-sat)
"""

VC_CBITS_CDIV = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int) (y Int))
      (=> (and (<= 0 x) (< 0 y))
          (<= 0 (land 255 (div1 x y)))))))
(check-sat)
"""

VC_NESTED_FORALL = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((n Int))
      (=> (and (<= 0 n) (forall ((k Int)) (=> (and (<= 0 k) (< k n)) (<= 0 k))))
          (<= 0 n)))))
(check-sat)
"""

VC_EXISTS = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((n Int))
      (=> (<= 0 n)
          (exists ((k Int)) (and (<= 0 k) (<= k n)))))))
(check-sat)
"""

VC_USER_DEFINE_FUN = """\
(set-logic ALL)
;; "L_inc"
(define-fun L_inc ((x Int)) Int (+ x 1))
;; "P_pos"
(declare-fun P_pos (Int) Bool)
;; "P_pos'def"
(assert (forall ((x Int)) (= (P_pos x) (<= 0 (L_inc x)))))
;; Goal "wp"
(assert
  (not
    (forall ((x Int))
      (=> (<= 0 x) (P_pos x)))))
(check-sat)
"""

VC_ANNOTATED_PATTERN = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int))
      (! (=> (<= 0 x) (<= 0 (+ x 1)))
         :pattern ((bvadd x #x00000001))))))
(check-sat)
"""

# Guaranteed-blocked VCs (must fail translate_smt2_vc_to_rocq AND return non-empty blocker)
VC_BLOCKED_NO_MARKER = "(set-logic ALL)\n(assert (= 0 1))\n(check-sat)\n"
VC_BLOCKED_NOT_NEGATED = '(set-logic ALL)\n;; Goal "wp"\n(assert (= 0 0))\n(check-sat)\n'
VC_BLOCKED_BITVEC = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x (_ BitVec 32)))
      (= (bvadd x #x00000000) x))))
(check-sat)
"""
VC_BLOCKED_INDEXED_FP = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Real))
      (fp.isFinite64 ((_ to_fp 11 53) RNE x)))))
(check-sat)
"""
VC_BLOCKED_FP_ADD = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Float64) (y Float64))
      (fp.isFinite64 (fp.add RNE x y)))))
(check-sat)
"""
VC_BLOCKED_SQRT = """\
(set-logic ALL)
(declare-fun sqrt (Real) Real)
;; Goal "wp"
(assert
  (not
    (forall ((x Real))
      (=> (<= 0.0 x) (<= 0.0 (sqrt x))))))
(check-sat)
"""
VC_BLOCKED_CUSTOM_SORT = """\
(set-logic ALL)
(declare-sort S1_point 0)
;; Goal "wp"
(assert
  (not
    (forall ((p S1_point)) (= p p))))
(check-sat)
"""
VC_BLOCKED_UNINTERP_USER = """\
(set-logic ALL)
(declare-fun L_mystery (Int) Int)
;; "Q_mystery_ax"
(assert (forall ((x Int)) (= (L_mystery x) 0)))
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= (L_mystery x) 0))))
(check-sat)
"""
VC_BLOCKED_FORGED_DEF = """\
(set-logic ALL)
(declare-fun P_evil (Int) Bool)
;; "P_evil'def"
(assert false)
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (P_evil x))))
(check-sat)
"""
VC_CLASS3_RECURSIVE_DEF = """\
(set-logic ALL)
(declare-fun L_sum (Int) Int)
;; "L_sum'def"
(assert (forall ((n Int)) (= (L_sum n) (ite (<= n 0) 0 (+ n (L_sum (- n 1)))))))
;; Goal "wp"
(assert
  (not
    (forall ((n Int)) (=> (<= 0 n) (<= 0 (L_sum n))))))
(check-sat)
"""
VC_BLOCKED_STRING = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= (str.len "abc") 3))))
(check-sat)
"""


# ---------------------------------------------------------------------------
# 1. Interface Constants & Feature Extraction Tests
# ---------------------------------------------------------------------------


def test_locked_constants_and_feature_serialization() -> None:
    assert TIER1_STRATEGIES == ("rocq_lia", "rocq_cdiv_nia", "rocq_cbits", "rocq_flocq", "rocq_mem", "default")
    assert TIER2_STRATEGIES == ("cvc5_cpc_ethos", "z3_proof")
    assert VALID_POLICIES == ("off", "rules", "learned")

    f = extract_vc_features(VC_MEMORY)
    assert isinstance(f, VcFeatures)
    assert f.has_memory is True
    assert f.has_mem_shift is True
    assert f.has_map_get_set is True
    assert f.has_separated is True
    assert f.static_tier1_blocker == ""
    assert f.sexpr_node_count > 0
    assert f.max_ast_depth >= 4

    as_dict = f.to_dict()
    assert set(as_dict.keys()) == {
        "sexpr_node_count",
        "max_ast_depth",
        "assertion_count",
        "decl_fun_count",
        "decl_const_count",
        "forall_count",
        "exists_count",
        "let_count",
        "ite_count",
        "has_memory",
        "has_mem_shift",
        "has_map_get_set",
        "has_separated",
        "has_cint",
        "has_cdiv",
        "has_cbits",
        "has_cfloat",
        "has_cmath",
        "has_nonlinear_mul",
        "has_bitvec",
        "static_tier1_blocker",
        "extraction_ms",
    }

    vec = f.to_numeric_vector()
    assert all(isinstance(v, float) for v in vec.values())
    assert "extraction_ms" not in vec
    assert vec["has_memory"] == 1.0
    assert vec["has_static_tier1_blocker"] == 0.0


def test_feature_extraction_timing_under_1ms_median() -> None:
    corpus = [VC_LIA, VC_CDIV, VC_NONLINEAR_MUL, VC_CBITS, VC_CFLOAT, VC_CMATH, VC_MEMORY, VC_USER_DEFINE_FUN]
    # Warm up regex/import caches once
    for vc in corpus:
        extract_vc_features(vc)

    samples_ms: list[float] = []
    for _ in range(5):
        for vc in corpus:
            samples_ms.append(extract_vc_features(vc).extraction_ms)

    med = statistics.median(samples_ms)
    assert med < 1.0, f"Expected <1.0 ms median feature extraction, got {med:.4f} ms"


# ---------------------------------------------------------------------------
# 2. Zero-False-Positive Static Tier-1 Blocker Tests
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "name,smt2",
    [
        ("lia", VC_LIA),
        ("cdiv", VC_CDIV),
        ("nonlinear_mul", VC_NONLINEAR_MUL),
        ("cbits", VC_CBITS),
        ("cfloat", VC_CFLOAT),
        ("cmath", VC_CMATH),
        ("memory", VC_MEMORY),
        ("nested_forall", VC_NESTED_FORALL),
        ("exists", VC_EXISTS),
        ("user_define_fun", VC_USER_DEFINE_FUN),
        ("annotated_pattern", VC_ANNOTATED_PATTERN),
    ],
)
def test_zero_false_positives_on_translatable_vcs(name: str, smt2: str) -> None:
    tr = translate_smt2_vc_to_rocq(smt2, f"fp_check_{name}")
    assert tr.ok is True, f"Fixture {name} should translate cleanly, got error: {tr.error}"
    blocker = detect_static_tier1_blocker(smt2)
    assert blocker == "", f"FALSE POSITIVE blocker {blocker!r} on translatable VC {name}"


@pytest.mark.parametrize(
    "name,smt2",
    [
        ("no_marker", VC_BLOCKED_NO_MARKER),
        ("not_negated", VC_BLOCKED_NOT_NEGATED),
        ("bitvec", VC_BLOCKED_BITVEC),
        ("indexed_fp", VC_BLOCKED_INDEXED_FP),
        ("fp_add", VC_BLOCKED_FP_ADD),
        ("sqrt", VC_BLOCKED_SQRT),
        ("custom_sort", VC_BLOCKED_CUSTOM_SORT),
        ("uninterp_user", VC_BLOCKED_UNINTERP_USER),
        ("forged_def", VC_BLOCKED_FORGED_DEF),
        ("string", VC_BLOCKED_STRING),
    ],
)
def test_static_tier1_blocker_flags_guaranteed_unsupported_vcs(name: str, smt2: str) -> None:
    tr = translate_smt2_vc_to_rocq(smt2, f"blk_check_{name}")
    assert tr.ok is False, f"Blocked fixture {name} unexpectedly translated!"
    blocker = detect_static_tier1_blocker(smt2)
    assert blocker != "", f"Expected non-empty static blocker for guaranteed unsupported VC {name}"


def test_class3_recursive_def_not_statically_blocked() -> None:
    # Conservative zero-FP invariant: a `declare-fun` with a valid `'def`/`_def` head
    # must NOT be statically blocked by `detect_static_tier1_blocker` (let Tier-1
    # `translate_smt2_vc_to_rocq` decide, so zero false positives ever occur even if
    # verified Class-3 recursion support is enabled in Tier 1).
    assert detect_static_tier1_blocker(VC_CLASS3_RECURSIVE_DEF) == ""
    tr = translate_smt2_vc_to_rocq(VC_CLASS3_RECURSIVE_DEF, "class3_rec_check")
    # Note: current vc_to_rocq.py rejects Class-3 recursive defs fail-closed,
    # and if future support enables tr.ok == True, zero-FP invariant still holds.
    assert tr.ok in (True, False)


# ---------------------------------------------------------------------------
# 3. Deterministic Strategy Routing Tests (`off`, `rules`, `learned`)
# ---------------------------------------------------------------------------


def test_select_strategy_invalid_policy_raises() -> None:
    with pytest.raises(ValueError):
        select_strategy(VC_LIA, policy="invalid_policy")


def test_select_strategy_off_policy() -> None:
    d = select_strategy(VC_BLOCKED_BITVEC, policy="off", coqc_timeout_sec=10, smt_timeout_sec=7)
    assert isinstance(d, StrategyDecision)
    assert d.policy == "off"
    assert d.tier1_skipped_reason == ""
    assert d.model_used is False
    assert d.features is None
    assert d.steps == (
        StrategyStep("default", 1, 10),
        StrategyStep("cvc5_cpc_ethos", 2, 7),
    )

    d_z3 = select_strategy(VC_LIA, policy="off", coqc_timeout_sec=8, smt_timeout_sec=6, allow_z3_fallback=True)
    assert d_z3.steps == (
        StrategyStep("default", 1, 8),
        StrategyStep("cvc5_cpc_ethos", 2, 6),
        StrategyStep("z3_proof", 2, 6),
    )
    assert d_z3.to_dict()["policy"] == "off"


@pytest.mark.parametrize(
    "smt2,expected_primary",
    [
        (VC_LIA, "rocq_lia"),
        (VC_CDIV, "rocq_cdiv_nia"),
        (VC_NONLINEAR_MUL, "rocq_cdiv_nia"),
        (VC_CBITS, "rocq_cbits"),
        (VC_CFLOAT, "rocq_flocq"),
        (VC_CMATH, "rocq_flocq"),
        (VC_MEMORY, "rocq_mem"),
    ],
)
def test_select_strategy_rules_routes_all_domains(smt2: str, expected_primary: str) -> None:
    d = select_strategy(smt2, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=9)
    assert d.policy == "rules"
    assert d.tier1_skipped_reason == ""
    assert d.model_used is False
    assert d.features is not None
    assert d.steps[0] == StrategyStep(expected_primary, 1, 5)
    # Fallback default must never be starved below full coqc_timeout_sec
    assert d.steps[1] == StrategyStep("default", 1, 10)
    assert d.steps[2] == StrategyStep("cvc5_cpc_ethos", 2, 9)


@pytest.mark.parametrize(
    "smt2",
    [
        VC_MEMORY_LARGE,
        VC_NESTED_FORALL,
        VC_EXISTS,
        VC_MEMORY_CDIV,
        VC_MEMORY_NONLINEAR_MUL,
        VC_MEMORY_CBITS,
        VC_MEMORY_CFLOAT,
        VC_MEMORY_CMATH,
        VC_CBITS_CDIV,
    ],
)
def test_select_strategy_rules_routes_complex_mixed_or_quantified_directly_to_default(smt2: str) -> None:
    d = select_strategy(smt2, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=9)
    assert d.policy == "rules"
    assert d.tier1_skipped_reason == ""
    assert d.model_used is False
    assert d.features is not None
    assert d.steps == (
        StrategyStep("default", 1, 10),
        StrategyStep("cvc5_cpc_ethos", 2, 9),
    )


def test_select_strategy_budget_non_starving_and_tight_cutoff() -> None:
    # At coqc_timeout_sec=8: rocq_flocq gets min 5s, others get min 4s, fallback default always gets full 8s
    d_flocq_8 = select_strategy(VC_CFLOAT, policy="rules", coqc_timeout_sec=8, smt_timeout_sec=9)
    assert d_flocq_8.steps == (
        StrategyStep("rocq_flocq", 1, 5),
        StrategyStep("default", 1, 8),
        StrategyStep("cvc5_cpc_ethos", 2, 9),
    )

    d_lia_8 = select_strategy(VC_LIA, policy="rules", coqc_timeout_sec=8, smt_timeout_sec=9)
    assert d_lia_8.steps == (
        StrategyStep("rocq_lia", 1, 4),
        StrategyStep("default", 1, 8),
        StrategyStep("cvc5_cpc_ethos", 2, 9),
    )

    # At larger budgets, primary scales with coqc_budget // 2 and fallback keeps full coqc_budget
    d_flocq_20 = select_strategy(VC_CFLOAT, policy="rules", coqc_timeout_sec=20, smt_timeout_sec=9)
    assert d_flocq_20.steps == (
        StrategyStep("rocq_flocq", 1, 10),
        StrategyStep("default", 1, 20),
        StrategyStep("cvc5_cpc_ethos", 2, 9),
    )

    # Below 8s, route directly to `default` with full budget to avoid timeout fragmentation
    for tight_budget in (1, 3, 5, 7):
        d_tight = select_strategy(VC_CFLOAT, policy="rules", coqc_timeout_sec=tight_budget, smt_timeout_sec=9)
        assert d_tight.steps == (
            StrategyStep("default", 1, tight_budget),
            StrategyStep("cvc5_cpc_ethos", 2, 9),
        )


def test_default_selector_model_absent_and_learned_falls_back_to_rules() -> None:
    # Decision 4A: no unvalidated default selector_model.json shipped in repo
    assert not DEFAULT_MODEL_PATH.exists(), f"Unexpected default selector model present at {DEFAULT_MODEL_PATH}"
    for vc in (VC_LIA, VC_CDIV, VC_CBITS, VC_CFLOAT, VC_MEMORY, VC_MEMORY_CDIV):
        d_learned = select_strategy(vc, policy="learned", coqc_timeout_sec=10, smt_timeout_sec=9)
        d_rules = select_strategy(vc, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=9)
        assert d_learned.policy == "learned"
        assert d_learned.model_used is False
        assert d_learned.steps == d_rules.steps


def test_select_strategy_rules_skips_tier1_on_static_blocker() -> None:
    d = select_strategy(VC_BLOCKED_BITVEC, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=8)
    assert d.tier1_skipped_reason != ""
    assert all(s.tier == 2 for s in d.steps)
    assert d.steps == (StrategyStep("cvc5_cpc_ethos", 2, 8),)

    d_z3 = select_strategy(
        VC_BLOCKED_FP_ADD, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=8, allow_z3_fallback=True
    )
    assert d_z3.tier1_skipped_reason != ""
    assert d_z3.steps == (
        StrategyStep("cvc5_cpc_ethos", 2, 8),
        StrategyStep("z3_proof", 2, 8),
    )


def test_select_strategy_learned_valid_abstain_missing_malformed(tmp_path: Path) -> None:
    # 1. Valid decision tree JSON routing based on `has_cbits`
    model_path = tmp_path / "valid_model.json"
    tree = {
        "schema_version": "1.0.0",
        "model_type": "decision_tree_v1",
        "min_confidence": 0.6,
        "min_skip_tier1_confidence": 0.98,
        "tree": {
            "type": "split",
            "feature": "has_cbits",
            "threshold": 0.5,
            "left": {"type": "leaf", "label": "rocq_cdiv_nia", "confidence": 0.9, "samples": 12},
            "right": {"type": "leaf", "label": "rocq_cbits", "confidence": 0.95, "samples": 10},
        },
    }
    model_path.write_text(json.dumps(tree), encoding="utf-8")

    d_bits = select_strategy(VC_CBITS, policy="learned", model_path=model_path)
    assert d_bits.policy == "learned"
    assert d_bits.model_used is True
    assert d_bits.steps[0].strategy == "rocq_cbits"

    d_lia = select_strategy(VC_LIA, policy="learned", model_path=model_path)
    assert d_lia.model_used is True
    assert d_lia.steps[0].strategy == "rocq_cdiv_nia"

    # Static blocker still short-circuits safely under learned policy
    d_blk = select_strategy(VC_BLOCKED_BITVEC, policy="learned", model_path=model_path)
    assert d_blk.tier1_skipped_reason != ""
    assert d_blk.model_used is False
    assert all(s.tier == 2 for s in d_blk.steps)

    # 2. Missing model -> clean fallback to rules
    missing_path = tmp_path / "does_not_exist.json"
    d_missing = select_strategy(VC_LIA, policy="learned", model_path=missing_path)
    assert d_missing.policy == "learned"
    assert d_missing.model_used is False
    assert d_missing.steps[0].strategy == "rocq_lia"

    # 3. Abstaining leaf -> clean fallback to rules
    abstain_path = tmp_path / "abstain_model.json"
    abstain_path.write_text(
        json.dumps({"tree": {"type": "leaf", "label": "abstain", "confidence": 0.2, "samples": 2}}),
        encoding="utf-8",
    )
    d_abs = select_strategy(VC_CFLOAT, policy="learned", model_path=abstain_path)
    assert d_abs.model_used is False
    assert d_abs.steps[0].strategy == "rocq_flocq"

    # 4. Low-confidence skip_tier1 -> must abstain and fall back to rules (zero-FP safety)
    low_skip_path = tmp_path / "low_skip_model.json"
    low_skip_path.write_text(
        json.dumps(
            {
                "min_skip_tier1_confidence": 0.98,
                "tree": {"type": "leaf", "label": "skip_tier1", "confidence": 0.85, "samples": 10},
            }
        ),
        encoding="utf-8",
    )
    d_low = select_strategy(VC_LIA, policy="learned", model_path=low_skip_path)
    assert d_low.model_used is False
    assert d_low.tier1_skipped_reason == ""
    assert d_low.steps[0].strategy == "rocq_lia"

    # 5. Malformed JSON -> clean fallback to rules
    bad_path = tmp_path / "malformed.json"
    bad_path.write_text("{not valid json!!!", encoding="utf-8")
    d_bad = select_strategy(VC_MEMORY, policy="learned", model_path=bad_path)
    assert d_bad.model_used is False
    assert d_bad.steps[0].strategy == "rocq_mem"


# ---------------------------------------------------------------------------
# 4. Cross-File Training & Decision-Tree Round-Trip Tests
# ---------------------------------------------------------------------------


def test_group_kfold_splits_zero_target_leakage() -> None:
    records = [{"vc_name": f"vc_{g}_{j}", "target_group": f"file_{g}.c"} for g in range(6) for j in range(3 + (g % 2))]
    splits = group_kfold_splits(records, k=4)
    assert len(splits) == 4

    seen_test_indices: list[int] = []
    for train_idxs, test_idxs in splits:
        train_groups = {records[i]["target_group"] for i in train_idxs}
        test_groups = {records[i]["target_group"] for i in test_idxs}
        assert train_groups.isdisjoint(test_groups), f"Leakage between folds: {train_groups & test_groups}"
        assert set(train_idxs).isdisjoint(set(test_idxs))
        assert len(train_idxs) + len(test_idxs) == len(records)
        seen_test_indices.extend(test_idxs)

    assert sorted(seen_test_indices) == list(range(len(records)))


def test_decision_tree_train_export_reload_roundtrip(tmp_path: Path) -> None:
    samples: list[tuple[dict[str, float], str]] = []
    for i in range(12):
        samples.append(({"has_cbits": 1.0, "has_cfloat": 0.0, "sexpr_node_count": float(20 + i)}, "rocq_cbits"))
        samples.append(({"has_cbits": 0.0, "has_cfloat": 1.0, "sexpr_node_count": float(25 + i)}, "rocq_flocq"))
        samples.append(({"has_cbits": 0.0, "has_cfloat": 0.0, "sexpr_node_count": float(10 + i)}, "rocq_lia"))

    tree = train_decision_tree(samples, max_depth=4, min_samples_leaf=5)
    payload = build_model_payload(
        tree, max_depth=4, min_samples_leaf=5, training_samples=len(samples), training_groups=6
    )
    model_file = tmp_path / "roundtrip_model.json"
    model_file.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    reloaded = json.loads(model_file.read_text(encoding="utf-8"))

    assert (
        evaluate_decision_tree(reloaded, {"has_cbits": 1.0, "has_cfloat": 0.0, "sexpr_node_count": 30.0})
        == "rocq_cbits"
    )
    assert (
        evaluate_decision_tree(reloaded, {"has_cbits": 0.0, "has_cfloat": 1.0, "sexpr_node_count": 30.0})
        == "rocq_flocq"
    )
    assert (
        evaluate_decision_tree(reloaded, {"has_cbits": 0.0, "has_cfloat": 0.0, "sexpr_node_count": 15.0}) == "rocq_lia"
    )


def test_ab_evaluation_and_cli_dry_run_smoke(tmp_path: Path) -> None:
    # Build synthetic cross-file corpus where `rules` picks `rocq_lia` (slow: 600ms) on large ASTs
    # while `rocq_mem` is fast (100ms), so held-out `learned` strictly beats `rules`.
    records = []
    for g in range(6):
        for j in range(6):
            is_large = j >= 3
            smt2 = VC_LIA
            f = extract_vc_features(smt2)
            fdict = f.to_dict()
            fdict["sexpr_node_count"] = 500 if is_large else 20
            fvec = dict(f.to_numeric_vector())
            fvec["sexpr_node_count"] = 500.0 if is_large else 20.0
            t1_outcomes = {s: {"ok": True, "translated": True, "elapsed_ms": 800.0} for s in TIER1_STRATEGIES}
            if is_large:
                t1_outcomes["rocq_mem"] = {"ok": True, "translated": True, "elapsed_ms": 80.0}
                t1_outcomes["rocq_lia"] = {"ok": True, "translated": True, "elapsed_ms": 600.0}
                oracle = "rocq_mem"
            else:
                t1_outcomes["rocq_lia"] = {"ok": True, "translated": True, "elapsed_ms": 50.0}
                oracle = "rocq_lia"
            records.append(
                {
                    "vc_name": f"g{g}_vc{j}",
                    "smt2_path": f"/virtual/g{g}/vc{j}.smt2",
                    "target_group": f"target_{g}.c",
                    "features": fdict,
                    "feature_vector": fvec,
                    "any_tier1_translated": True,
                    "tier1_outcomes": t1_outcomes,
                    "tier2_outcomes": {"cvc5_cpc_ethos": {"ok": True, "elapsed_ms": 300.0}},
                    "oracle_label": oracle,
                }
            )

    report, final_model = evaluate_ab_policies(records, k_folds=3, max_depth=3, min_samples_leaf=4)
    assert report["promote_learned"] is True
    assert report["held_out_ab"]["learned"]["false_positive_skips"] == 0
    assert report["held_out_ab"]["learned"]["total_wall_ms"] <= 0.95 * report["held_out_ab"]["rules"]["total_wall_ms"]
    assert final_model["corpus_summary"]["vcs_total"] == len(records)
    assert final_model["corpus_summary"]["target_groups_total"] == 6
    assert final_model["held_out_ab_summary"]["promote_learned"] is True
    assert final_model["held_out_ab_summary"]["rules"] == report["held_out_ab"]["rules"]
    assert final_model["held_out_ab_summary"]["learned"] == report["held_out_ab"]["learned"]

    # Smoke test CLI --dry-run-translate-only + --only-promote-if-better
    vcs_dir = tmp_path / "vcs"
    for grp, content in [("t1", VC_LIA), ("t2", VC_CBITS), ("t3", VC_CFLOAT), ("t4", VC_BLOCKED_BITVEC)]:
        d = vcs_dir / grp
        d.mkdir(parents=True)
        (d / f"{grp}_goal_Why3_CVC5.smt2").write_text(content, encoding="utf-8", newline="\n")

    out_report = tmp_path / "dry_report.json"
    out_model = tmp_path / "dry_model.json"
    rc = train_main(
        [
            "--smt2-dir",
            str(vcs_dir),
            "--dry-run-translate-only",
            "--out-report",
            str(out_report),
            "--out-model",
            str(out_model),
            "--only-promote-if-better",
        ]
    )
    assert rc == 0
    rep_data = json.loads(out_report.read_text(encoding="utf-8"))
    assert rep_data["vcs_total"] == 4
    assert rep_data["held_out_ab"]["rules"]["tier1_skipped_unsupported"] == 1
    assert rep_data["held_out_ab"]["rules"]["false_positive_skips"] == 0


def test_derive_oracle_label_simplicity_tie_breaking() -> None:
    t2 = {"cvc5_cpc_ethos": {"ok": True, "elapsed_ms": 500.0}}

    # Exact tie across all Tier-1 strategies must pick simplest (`rocq_lia`), NOT alphabetical (`rocq_cbits`)
    all_tied = {s: {"ok": True, "elapsed_ms": 100.0} for s in TIER1_STRATEGIES}
    assert _derive_oracle_label(all_tied, t2) == "rocq_lia"

    # Simplicity chain within 10ms tolerance:
    # rocq_lia < rocq_cdiv_nia < rocq_cbits < rocq_mem < rocq_flocq < default
    chain = ("rocq_lia", "rocq_cdiv_nia", "rocq_cbits", "rocq_mem", "rocq_flocq", "default")
    for idx, expected in enumerate(chain):
        subset = {
            strat: {"ok": True, "elapsed_ms": 100.0 + (0.0 if strat != expected else 5.0)} for strat in chain[idx:]
        }
        assert _derive_oracle_label(subset, t2) == expected

    # Specifically verify rocq_mem beats rocq_flocq within tie tolerance (even though 'f' < 'm')
    mem_vs_flocq = {
        "rocq_flocq": {"ok": True, "elapsed_ms": 100.0},
        "rocq_mem": {"ok": True, "elapsed_ms": 108.0},
        "default": {"ok": True, "elapsed_ms": 100.0},
    }
    assert _derive_oracle_label(mem_vs_flocq, t2) == "rocq_mem"

    # Genuinely faster strategy beyond 10ms tie tolerance still wins
    flocq_faster = {
        "rocq_flocq": {"ok": True, "elapsed_ms": 100.0},
        "rocq_lia": {"ok": True, "elapsed_ms": 125.0},
    }
    assert _derive_oracle_label(flocq_faster, t2) == "rocq_flocq"


def test_build_model_payload_includes_provenance_metadata() -> None:
    tree = {"type": "leaf", "label": "rocq_lia", "confidence": 1.0, "samples": 10}
    corpus_meta = {"vcs_total": 10, "target_groups_total": 2, "oracle_label_counts": {"rocq_lia": 10}}
    ab_meta = {"promote_learned": False, "wall_time_promotion_threshold": 0.95}
    payload = build_model_payload(
        tree,
        max_depth=4,
        min_samples_leaf=5,
        training_samples=10,
        training_groups=2,
        corpus_summary=corpus_meta,
        held_out_ab_summary=ab_meta,
    )
    assert payload["corpus_summary"] == corpus_meta
    assert payload["held_out_ab_summary"] == ab_meta

    # Default empty dicts when omitted so schema always includes provenance keys
    bare_payload = build_model_payload(
        tree,
        max_depth=4,
        min_samples_leaf=5,
        training_samples=10,
        training_groups=2,
    )
    assert bare_payload["corpus_summary"] == {}
    assert bare_payload["held_out_ab_summary"] == {}


def test_evaluate_ab_policies_promotion_requires_5pct_margin_or_strict_tier1_gain() -> None:
    def _make_corpus(*, lia_large_ms: float, mem_large_ms: float, lia_large_ok: bool = True) -> list[dict]:
        recs = []
        for g in range(6):
            for j in range(6):
                is_large = j >= 3
                f = extract_vc_features(VC_LIA)
                fdict = f.to_dict()
                fdict["sexpr_node_count"] = 500 if is_large else 20
                fdict["extraction_ms"] = 0.0
                fvec = dict(f.to_numeric_vector())
                fvec["sexpr_node_count"] = 500.0 if is_large else 20.0
                t1_outcomes = {s: {"ok": True, "translated": True, "elapsed_ms": 1000.0} for s in TIER1_STRATEGIES}
                if is_large:
                    t1_outcomes["rocq_lia"] = {"ok": lia_large_ok, "translated": True, "elapsed_ms": lia_large_ms}
                    t1_outcomes["default"] = {"ok": lia_large_ok, "translated": True, "elapsed_ms": lia_large_ms}
                    t1_outcomes["rocq_mem"] = {"ok": True, "translated": True, "elapsed_ms": mem_large_ms}
                    oracle = "rocq_mem"
                else:
                    t1_outcomes["rocq_lia"] = {"ok": True, "translated": True, "elapsed_ms": 100.0}
                    oracle = "rocq_lia"
                recs.append(
                    {
                        "vc_name": f"g{g}_vc{j}",
                        "smt2_path": f"/virtual/g{g}/vc{j}.smt2",
                        "target_group": f"target_{g}.c",
                        "features": fdict,
                        "feature_vector": fvec,
                        "any_tier1_translated": True,
                        "tier1_outcomes": t1_outcomes,
                        "tier2_outcomes": {"cvc5_cpc_ethos": {"ok": True, "elapsed_ms": 300.0}},
                        "oracle_label": oracle,
                    }
                )
        return recs

    # 1. Tiny wall-time speedup (~2% faster, same Tier-1 count) -> MUST NOT promote
    # rules wall: 18*100 + 18*200 = 5400ms; learned wall: 18*100 + 18*194 = 5292ms (~0.98 * rules)
    small_gain_recs = _make_corpus(lia_large_ms=200.0, mem_large_ms=194.0, lia_large_ok=True)
    rep_small, _ = evaluate_ab_policies(small_gain_recs, k_folds=3, max_depth=3, min_samples_leaf=4)
    assert rep_small["held_out_ab"]["learned"]["total_wall_ms"] < rep_small["held_out_ab"]["rules"]["total_wall_ms"]
    assert (
        rep_small["held_out_ab"]["learned"]["tier1_certified"] == rep_small["held_out_ab"]["rules"]["tier1_certified"]
    )
    assert rep_small["promote_learned"] is False

    # 2. >=5% wall-time speedup (exact 5% or better, zero regressions) -> MUST promote
    # rules wall: 18*100 + 18*200 = 5400ms; learned wall: 18*100 + 18*180 = 5040ms (~0.933 * rules)
    real_gain_recs = _make_corpus(lia_large_ms=200.0, mem_large_ms=180.0, lia_large_ok=True)
    rep_real, _ = evaluate_ab_policies(real_gain_recs, k_folds=3, max_depth=3, min_samples_leaf=4)
    assert (
        rep_real["held_out_ab"]["learned"]["total_wall_ms"] <= 0.95 * rep_real["held_out_ab"]["rules"]["total_wall_ms"]
    )
    assert rep_real["promote_learned"] is True

    # 3. Strict Tier-1 certification increase (even with slower wall time than Tier-2 fallback) -> MUST promote
    tier1_gain_recs = _make_corpus(lia_large_ms=100.0, mem_large_ms=900.0, lia_large_ok=False)
    rep_t1, _ = evaluate_ab_policies(tier1_gain_recs, k_folds=3, max_depth=3, min_samples_leaf=4)
    assert rep_t1["held_out_ab"]["learned"]["tier1_certified"] > rep_t1["held_out_ab"]["rules"]["tier1_certified"]
    assert rep_t1["promote_learned"] is True


# ---------------------------------------------------------------------------
# 5. Track V (V1-V4) Zero-False-Positive Blocker & wp_certify Alignment Tests
# ---------------------------------------------------------------------------

VC_V1_LET_WRAPPED = """\
(set-logic ALL)
(declare-fun P_kstrtobool_fmt_false ((Array addr Int) addr) Bool)
;; "P_kstrtobool_fmt_false'def"
(assert (forall ((Mchar (Array addr Int)) (s addr))
  (let ((x (select Mchar (shift s 0))))
    (let ((x1 (select Mchar (shift s 1))))
      (= (P_kstrtobool_fmt_false Mchar s)
         (or (= x 48) (or (= x 78) (or (= x 110)
             (and (or (= x 79) (= x 111)) (or (= x1 70) (= x1 102)))))))))))
;; Goal "wp"
(assert
  (not
    (forall ((Mchar (Array addr Int)) (s addr))
      (=> (= (select Mchar (shift s 0)) 48)
          (P_kstrtobool_fmt_false Mchar s)))))
(check-sat)
"""

VC_V1_ITE_AND_PERM = """\
(set-logic ALL)
(declare-fun L_cmp (Int Int) Int)
;; "L_cmp'def"
(assert (forall ((a Int) (b Int))
  (ite (= b a) (= (L_cmp a b) 0)
       (ite (< a b) (= (L_cmp a b) (- 1)) (= (L_cmp a b) 1)))))
(declare-fun L_perm_sub (Int addr) Int)
;; "L_perm_sub'def"
(assert (forall ((p addr) (n Int))
  (= (L_perm_sub n p) (+ n (offset p)))))
(declare-fun L_sym_rhs (Int) Int)
;; "L_sym_rhs'def"
(assert (forall ((k Int))
  (= (+ k 1) (L_sym_rhs k))))
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (p addr))
      (=> (is_uint64 a)
          (and (= (L_cmp a a) 0)
               (= (L_perm_sub a p) (+ a (offset p)))
               (= (L_sym_rhs a) (+ a 1)))))))
(check-sat)
"""

VC_V2_CLASS3A_STRNLEN = """\
(set-logic ALL)
(declare-fun L_strnlen ((Array addr Int) addr Int) Int)
;; "L_strnlen_def"
(assert (forall ((Mchar (Array addr Int)) (s addr) (cnt Int))
  (= (L_strnlen Mchar s cnt)
     (ite (or (= cnt 0) (= (select Mchar (shift s 0)) 0))
          0
          (to_uint64 (+ 1 (L_strnlen Mchar (shift s 1) (to_uint64 (+ (- 1) cnt)))))))))
;; Goal "wp"
(assert
  (not
    (forall ((Mchar (Array addr Int)) (s addr))
      (= (L_strnlen Mchar s 0) 0))))
(check-sat)
"""

VC_V2_CLASS3B_SHIFT_SCANS = """\
(set-logic ALL)
(declare-fun L_cmp (Int Int) Int)
;; "L_cmp'def"
(assert (forall ((a Int) (b Int))
  (ite (= b a) (= (L_cmp a b) 0) (ite (< a b) (= (L_cmp a b) (- 1)) (= (L_cmp a b) 1)))))
(declare-fun P_isspace (Int) Bool)
;; "P_isspace'def"
(assert (forall ((c Int)) (= (P_isspace c) (or (= c 32) (= c 9)))))
(declare-fun L_strlen ((Array addr Int) addr) Int)
;; "L_strlen_def"
(assert (forall ((Mchar (Array addr Int)) (s addr))
  (= (L_strlen Mchar s)
     (ite (= (select Mchar (shift s 0)) 0)
          0
          (to_uint64 (+ 1 (L_strlen Mchar (shift s 1))))))))
(declare-fun L_skip_spaces ((Array addr Int) addr) addr)
;; "L_skip_spaces_def"
(assert (forall ((Mchar (Array addr Int)) (str addr))
  (= (L_skip_spaces Mchar str)
     (ite (P_isspace (select Mchar str))
          (L_skip_spaces Mchar (shift str 1))
          str))))
(declare-fun L_strncmp ((Array addr Int) addr addr Int) Int)
;; "L_strncmp_def"
(assert (forall ((Mchar (Array addr Int)) (cs addr) (ct addr) (n Int))
  (= (L_strncmp Mchar cs ct n)
     (let ((x (select Mchar (shift ct 0))))
       (let ((x1 (select Mchar (shift cs 0))))
         (ite (= n (- 1))
              0
              (ite (= x x1)
                   (L_strncmp Mchar (shift cs 1) (shift ct 1) (+ (- 1) n))
                   (L_cmp (to_uint8 x1) (to_uint8 x)))))))))
;; Goal "wp"
(assert
  (not
    (forall ((Mchar (Array addr Int)) (s addr) (t addr))
      (=> (and (= (select Mchar (shift s 0)) 0) (not (P_isspace (select Mchar s))))
          (and (= (L_strlen Mchar s) 0)
               (= (L_skip_spaces Mchar s) s)
               (= (L_strncmp Mchar s t (- 1)) 0))))))
(check-sat)
"""

VC_V3_GROUND_TABLES = (
    "(set-logic ALL)\n"
    "(declare-fun P_isupper (Int) Bool)\n"
    ';; "P_isupper\'def"\n'
    "(assert (forall ((c Int)) (= (P_isupper c) (and (<= 65 c) (<= c 90)))))\n"
    "(declare-fun L_tolower (Int) Int)\n"
    + "\n".join(f';; "Q_{chr(97 + i)}"\n(assert (= (L_tolower {65 + i}) {97 + i}))' for i in range(26))
    + '\n;; "Q_pl"\n'
    "(assert (forall ((c Int)) (=> (not (P_isupper c)) (= (L_tolower c) c))))\n"
    "(declare-fun L_hex_to_bin (Int) Int)\n"
    ';; "Q_A0"\n'
    "(assert (= (L_hex_to_bin 48) 0))\n"
    ';; "Q_AA"\n'
    "(assert (and (= (L_hex_to_bin 65) 10) (= (L_hex_to_bin 97) (L_hex_to_bin 65))))\n"
    ';; Goal "wp"\n'
    "(assert\n"
    "  (not\n"
    "    (forall ((c Int))\n"
    "      (=> (= c 88)\n"
    "          (and (= (L_tolower c) 120)\n"
    "               (= (L_hex_to_bin 48) 0)\n"
    "               (= (L_hex_to_bin 97) 10))))))\n"
    "(check-sat)\n"
)

VC_BLOCKED_UNINTERP_NO_Q = """\
(set-logic ALL)
(declare-fun L_bare_uninterp (Int) Int)
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= (L_bare_uninterp x) 0))))
(check-sat)
"""

VC_BLOCKED_Q_FALSE_ONLY = """\
(set-logic ALL)
(declare-fun L_qfalse_only (Int) Int)
;; "Q_false"
(assert false)
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= (L_qfalse_only x) 0))))
(check-sat)
"""

VC_BLOCKED_FORGED_GUARD = """\
(set-logic ALL)
(declare-fun L_forged_guard (Int) Int)
;; "L_forged_guard'def"
(assert (forall ((x Int))
  (=> false (= (L_forged_guard x) 1))))
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= (L_forged_guard x) 1))))
(check-sat)
"""

VC_BLOCKED_SORT_GUARDED_DEF = """\
(set-logic ALL)
(declare-fun L_sort_guarded (Int) Int)
;; "L_sort_guarded'def"
(assert (forall ((n Int))
  (=> (is_uint64 n) (= (L_sort_guarded n) 0))))
;; Goal "wp"
(assert
  (not
    (= (L_sort_guarded (- 1)) 0)))
(check-sat)
"""


@pytest.mark.parametrize(
    "name,smt2",
    [
        ("v1_let_wrapped", VC_V1_LET_WRAPPED),
        ("v1_ite_perm", VC_V1_ITE_AND_PERM),
        ("v2_class3a_strnlen", VC_V2_CLASS3A_STRNLEN),
        ("v2_class3b_shift_scans", VC_V2_CLASS3B_SHIFT_SCANS),
        ("v3_ground_tables", VC_V3_GROUND_TABLES),
    ],
)
def test_track_v_zero_false_positive_blocker_and_routing(name: str, smt2: str) -> None:
    tr = translate_smt2_vc_to_rocq(smt2, f"track_v_fp_{name}")
    assert tr.ok is True, f"Track V fixture {name} should translate cleanly, got error: {tr.error}"
    blocker = detect_static_tier1_blocker(smt2)
    assert blocker == "", f"FALSE POSITIVE blocker {blocker!r} on Track V fixture {name}"
    decision = select_strategy(smt2, policy="rules", coqc_timeout_sec=10, smt_timeout_sec=9)
    assert decision.tier1_skipped_reason == ""
    assert any(step.tier == 1 for step in decision.steps)
    assert any(step.strategy == "default" and step.tier == 1 for step in decision.steps)


@pytest.mark.parametrize(
    "name,smt2",
    [
        ("uninterp_no_q", VC_BLOCKED_UNINTERP_NO_Q),
        ("q_false_only", VC_BLOCKED_Q_FALSE_ONLY),
        ("forged_guard", VC_BLOCKED_FORGED_GUARD),
        ("sort_guarded_def", VC_BLOCKED_SORT_GUARDED_DEF),
    ],
)
def test_track_v_adversarial_blocked_cases_still_blocked(name: str, smt2: str) -> None:
    tr = translate_smt2_vc_to_rocq(smt2, f"track_v_blk_{name}")
    assert tr.ok is False, f"Blocked fixture {name} unexpectedly translated!"
    blocker = detect_static_tier1_blocker(smt2)
    assert blocker != "", f"Expected non-empty static blocker for {name}"


def test_wp_certify_tier1_tracks_track_v_witness_and_defs(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from smt_cert import wp_certify

    # Mock coqc for Class 3b (3 shift-scan consistency witnesses)
    class3b_stdout = (
        "Closed under the global context\n"
        + (
            "Axioms:\n"
            "ClassicalEpsilon.constructive_indefinite_description :\n"
            "  forall (A : Type) (P : A -> Prop), (exists x : A, P x) -> {x : A | P x}\n"
            "Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        * 3
    )
    monkeypatch.setattr(wp_certify, "_run_cmd", lambda *a, **kw: (0, class3b_stdout, "", 0.05))
    res_3b = wp_certify._certify_single_vc_tier1_rocq(
        VC_V2_CLASS3B_SHIFT_SCANS,
        "v2_class3b_cert",
        tmp_path,
        tmp_path / "int_mem",
        tmp_path / "float_math",
        10,
        strategy="default",
    )
    assert res_3b["ok"] is True, res_3b
    assert res_3b["stage"] == "verified"
    assert res_3b["assumption_class"] == "classical_consistency_witness"
    assert res_3b["main_closed"] is True
    assert res_3b["consistency_witness_count"] == 3
    assert len(res_3b["consistency_witness_lemmas"]) == 3
    assert set(res_3b["user_recursive_defs"]) == {"L_strlen", "L_skip_spaces", "L_strncmp"}

    # Mock coqc for Class 3a Fixpoint and V3 Ground Table (Closed under the global context)
    monkeypatch.setattr(wp_certify, "_run_cmd", lambda *a, **kw: (0, "Closed under the global context\n", "", 0.02))
    res_3a = wp_certify._certify_single_vc_tier1_rocq(
        VC_V2_CLASS3A_STRNLEN,
        "v2_class3a_cert",
        tmp_path,
        tmp_path / "int_mem",
        tmp_path / "float_math",
        10,
        strategy="rocq_mem",
    )
    assert res_3a["ok"] is True, res_3a
    assert res_3a["assumption_class"] == "closed"
    assert res_3a["consistency_witness_count"] == 0
    assert res_3a["user_fixpoint_defs"] == ["L_strnlen"]
    assert res_3a["user_ground_table_defs"] == []

    res_v3 = wp_certify._certify_single_vc_tier1_rocq(
        VC_V3_GROUND_TABLES,
        "v3_tables_cert",
        tmp_path,
        tmp_path / "int_mem",
        tmp_path / "float_math",
        10,
        strategy="rocq_lia",
    )
    assert res_v3["ok"] is True, res_v3
    assert res_v3["assumption_class"] == "closed"
    assert res_v3["consistency_witness_count"] == 0
    assert set(res_v3["user_ground_table_defs"]) == {"L_tolower", "L_hex_to_bin"}
    assert res_v3["user_fixpoint_defs"] == []


def test_certify_wp_out_dir_records_classical_consistency_witness_summary(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import shutil

    from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH
    from smt_cert import wp_certify

    fake_rocq = tmp_path / "rocq_precompiled"
    shutil.copytree(PROJECT_ROOT / "rocq", fake_rocq)
    for sub in ("realizations_int_mem", "realizations_float_math"):
        vo_dir = fake_rocq / sub / "_build" / "default"
        vo_dir.mkdir(parents=True, exist_ok=True)
        (vo_dir / "Dummy.vo").write_bytes(b"VO_STUB")

    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    (wp_out / "strlen_goal_Why3_CVC5.smt2").write_text(VC_V2_CLASS3B_SHIFT_SCANS, encoding="utf-8", newline="\n")

    class3b_stdout = (
        "Closed under the global context\n"
        + (
            "Axioms:\n"
            "ClassicalEpsilon.constructive_indefinite_description :\n"
            "  forall (A : Type) (P : A -> Prop), (exists x : A, P x) -> {x : A | P x}\n"
            "Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        * 3
    )
    monkeypatch.setattr(wp_certify, "_run_cmd", lambda *a, **kw: (0, class3b_stdout, "", 0.04))

    report, rc = wp_certify.certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        tier2_fallback_only=True,
        strict=True,
    )
    assert rc == 0
    assert report["status"] == "certified"
    assert report["vcs_tier1_rocq"] == 1
    assert report["assumptions_summary"] == {
        "closed_under_the_global_context": 0,
        "reals_axioms_only": 0,
        "unexpected_axioms": 0,
        "classical_consistency_witness": 1,
    }
    t1 = report["vcs"][0]["tier1_rocq"]
    assert t1["assumption_class"] == "classical_consistency_witness"
    assert t1["consistency_witness_count"] == 3
