"""Comprehensive unit, positive correspondence, and adversarial drift tests for mlw_sync."""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

import pytest

# Ensure wp-why3-proofcheck/ is importable regardless of pytest invocation cwd.
_WP_ROOT = Path(__file__).resolve().parents[1]
if str(_WP_ROOT) not in sys.path:
    sys.path.insert(0, str(_WP_ROOT))

from mlw_sync.cli import main as cli_main  # noqa: E402
from mlw_sync.drift_auditor import (  # noqa: E402
    CANONICAL_MLW_DIR,
    DEFAULT_LIVE_HOST_MLW_DIR,
    DEFAULT_MANIFEST_PATH,
    audit_live_host_mlw,
    audit_mlw_against_manifest,
    audit_mlw_against_rocq,
    audit_pair_mlw_vs_rocq,
    compare_fingerprints,
    load_manifest,
)
from mlw_sync.ir import MlwFileSummary  # noqa: E402
from mlw_sync.rocq_parser import parse_rocq_text  # noqa: E402
from mlw_sync.whyml_parser import parse_mlw_directory, parse_mlw_file, parse_mlw_text  # noqa: E402

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _copy_canonical_dir(tmp_path: Path) -> Path:
    dst = tmp_path / "mlw"
    shutil.copytree(CANONICAL_MLW_DIR, dst)
    return dst


def _single_decl_mlw(
    theory: str,
    decl_body: str,
    *,
    container_kind: str = "theory",
    file_name: str = "fixture.mlw",
) -> MlwFileSummary:
    text = f"{container_kind} {theory}\n{decl_body}\nend\n"
    return parse_mlw_text(text, file_name)


# ---------------------------------------------------------------------------
# 1. Canonical 12-file inventory & manifest verification
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_canonical_mlw_inventory_exact_counts() -> None:
    summaries = parse_mlw_directory(CANONICAL_MLW_DIR)
    assert len(summaries) == 12

    expected_per_file = {
        "cbits.mlw": {"axioms": 119, "ac_clones": 3, "ac_axioms": 6, "lemmas": 38, "goals": 0},
        "cdiv.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 5, "goals": 0},
        "cfloat.mlw": {"axioms": 18, "ac_clones": 0, "ac_axioms": 0, "lemmas": 2, "goals": 0},
        "cint.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 37, "goals": 0},
        "cmath.mlw": {"axioms": 12, "ac_clones": 0, "ac_axioms": 0, "lemmas": 19, "goals": 0},
        "memaddr.mlw": {"axioms": 8, "ac_clones": 0, "ac_axioms": 0, "lemmas": 8, "goals": 0},
        "membytes_be.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 390, "goals": 0},
        "membytes_le.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 390, "goals": 0},
        "memory.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 5, "goals": 0},
        "sequence.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 4, "goals": 2},
        "vlist.mlw": {"axioms": 7, "ac_clones": 0, "ac_axioms": 0, "lemmas": 34, "goals": 0},
        "vset.mlw": {"axioms": 0, "ac_clones": 0, "ac_axioms": 0, "lemmas": 0, "goals": 0},
    }

    tot_axioms = 0
    tot_ac_clones = 0
    tot_ac_axioms = 0
    tot_lemmas = 0
    tot_goals = 0
    tot_theories = 0
    tot_modules = 0

    for fname, exp in expected_per_file.items():
        c = summaries[fname].counts()
        assert c["axioms"] == exp["axioms"], f"{fname} axioms"
        assert c["ac_clones"] == exp["ac_clones"], f"{fname} ac_clones"
        assert c["ac_axioms"] == exp["ac_axioms"], f"{fname} ac_axioms"
        assert c["lemmas"] == exp["lemmas"], f"{fname} lemmas"
        assert c["goals"] == exp["goals"], f"{fname} goals"
        tot_axioms += c["axioms"]
        tot_ac_clones += c["ac_clones"]
        tot_ac_axioms += c["ac_axioms"]
        tot_lemmas += c["lemmas"]
        tot_goals += c["goals"]
        tot_theories += c["theories"]
        tot_modules += c["modules"]

    assert tot_theories == 12
    assert tot_modules == 18
    assert tot_axioms == 164
    assert tot_ac_clones == 3
    assert tot_ac_axioms == 6
    assert tot_lemmas == 932
    assert tot_goals == 2
    assert tot_axioms + tot_ac_axioms + tot_lemmas + tot_goals == 1104

    # Every single one of the 1,104 canonical obligations has resolved binder types.
    for fname, summary in summaries.items():
        for obl in summary.obligations:
            assert "unknown" not in obl.fingerprint.binder_types, (
                f"Unresolved binder type in {fname}:{obl.theory}.{obl.name}: {obl.fingerprint.binder_types}"
            )


@pytest.mark.unit
def test_canonical_manifest_audit_passes_cleanly() -> None:
    manifest = load_manifest(DEFAULT_MANIFEST_PATH)
    assert manifest["totals"]["total_obligations"] == 1104
    assert manifest["totals"]["axioms"] == 164
    assert manifest["totals"]["ac_axioms"] == 6
    assert manifest["totals"]["lemmas"] == 932
    assert manifest["totals"]["goals"] == 2
    assert manifest["why3_typecheck"]["verified"] is True

    report = audit_mlw_against_manifest(CANONICAL_MLW_DIR, manifest=manifest, check_sha256=True)
    assert report.ok is True
    assert report.error_count == 0
    assert report.obligations_checked == 1104
    assert report.files_checked == 12


@pytest.mark.unit
def test_canonical_cfloat_and_membytes_fixes_present() -> None:
    cfloat = parse_mlw_file(CANONICAL_MLW_DIR / "cfloat.mlw")
    cfloat_obls = {d.name: d for d in cfloat.obligations}
    assert "is_finite_f32" in cfloat_obls["real_0_is_zero_f32"].fingerprint.guards
    assert "is_finite_f64" in cfloat_obls["real_0_is_zero_f64"].fingerprint.guards
    assert "is_finite_f32" in cfloat_obls["f32_to_f64"].fingerprint.guards
    assert "nonzero_guard" in cfloat_obls["f32_to_f64"].fingerprint.guards
    assert "overflow_round_guard_f32_pos" in cfloat_obls["to_f32_plus_infinity"].fingerprint.guards

    cfloat_defs = {d.name: d for d in cfloat.definitions}
    assert cfloat_defs["sign"].fingerprint.constructors == ("positive", "negative", "nan_sign")

    le = parse_mlw_file(CANONICAL_MLW_DIR / "membytes_le.mlw")
    be = parse_mlw_file(CANONICAL_MLW_DIR / "membytes_be.mlw")
    le_defs = {(d.theory, d.name): d for d in le.definitions}
    be_defs = {(d.theory, d.name): d for d in be.definitions}
    assert le_defs[("RWBytes", "bread_32bits")].fingerprint.byte_offsets == (0, 1, 2, 3)
    assert be_defs[("RWBytes", "bread_32bits")].fingerprint.byte_offsets == (3, 2, 1, 0)
    assert le_defs[("RWBytes", "bwrite_32bits")].fingerprint.byte_offsets == (3, 2, 1, 0)
    assert be_defs[("RWBytes", "bwrite_32bits")].fingerprint.byte_offsets == (0, 1, 2, 3)
    assert le_defs[("MemBytes", "memcpy")].fingerprint.field_accesses.count("offset") == 3
    assert be_defs[("MemBytes", "memcpy")].fingerprint.field_accesses.count("offset") == 3


# ---------------------------------------------------------------------------
# 2. Positive 1:1 structural correspondence on representative Rocq fixtures
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_positive_rocq_match_int_and_bitwise() -> None:
    mlw = _single_decl_mlw(
        "Cbits",
        """
  clone algebra.AC as Land with type t = int, function op = land, axiom .
  axiom land_mask: forall n x:int [land ((lsl 1 n) - 1) x].
    0 <= n -> is_uint n x -> land ((lsl 1 n) - 1) x = x
  axiom lsl_extraction_inf: forall x n m:int [bit_test (lsl x n) m].
    0 <= n -> 0 <= m -> m < n -> not (bit_test (lsl x n) m)
  lemma is_uint8_lsr: forall x y:int [to_uint8 (lsr x y)].
    0 <= y -> is_uint8 x -> to_uint8 (lsr x y) = lsr x y
""",
        file_name="cbits.mlw",
    )
    rocq = parse_rocq_text(
        """
Module Cbits.
  Theorem land_assoc : forall a b c : Z, land (land a b) c = land a (land b c).
  Proof. auto. Qed.

  Theorem land_comm : forall a b : Z, land a b = land b a.
  Proof. auto. Qed.

  Theorem land_mask : forall k v : Z,
    (0 <= k)%Z -> is_uint k v -> land (lsl 1 k - 1) v = v.
  Proof. auto. Qed.

  Theorem lsl_extraction_inf : forall x n m : Z,
    0 <= n -> 0 <= m -> m < n -> ~ (bit_test (lsl x n) m).
  Proof. auto. Qed.

  Lemma is_uint8_lsr : forall x y : Z,
    (y >= 0)%Z -> is_uint8 x -> to_uint8 (lsr x y) = lsr x y.
  Proof. auto. Qed.
End Cbits.
""",
        "CbitsRealization.v",
    )
    findings = audit_pair_mlw_vs_rocq(mlw, rocq)
    assert findings == []


@pytest.mark.unit
def test_positive_rocq_match_float_and_math() -> None:
    mlw_float = _single_decl_mlw(
        "Cfloat",
        """
  type sign = Positive | Negative | NaN_Sign
  axiom to_f32_plus_infinity: forall x. F32.round Rounding.RNE x >. F32.max_real -> is_positive_infinite_f32 (to_f32 x)
  lemma real_0_is_zero_f32: forall f:f32. is_finite_f32 f -> 0.0 = of_f32 f -> F32.is_zero f
  axiom f32_to_f64: forall f:f32 [to_f64 (of_f32 f)].
    is_finite_f32 f -> of_f32 f <> 0.0 -> to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f
  axiom positive_f32_sign: forall f:f32. F32.is_positive f <-> sign_f32 f = Positive
""",
        file_name="cfloat.mlw",
    )
    rocq_float = parse_rocq_text(
        """
Module Cfloat.
  Inductive sign : Type := Positive | Negative | NaN_Sign.

  Theorem to_f32_plus_infinity : forall x : R,
    (F32_round RNE x > F32_max_real)%R -> is_positive_infinite_f32 (to_f32 x).
  Proof. auto. Qed.

  Lemma real_0_is_zero_f32 : forall f : f32,
    is_finite_f32 f -> 0%R = of_f32 f -> F32_is_zero f.
  Proof. auto. Qed.

  Theorem f32_to_f64 : forall f : f32,
    is_finite_f32 f -> of_f32 f <> R0 -> to_f64 (of_f32 f) = to_float64 RNE f.
  Proof. auto. Qed.

  Theorem positive_f32_sign : forall f : f32,
    F32_is_positive f <-> sign_f32 f = Positive.
  Proof. auto. Qed.
End Cfloat.
""",
        "CfloatRealization.v",
    )
    assert audit_pair_mlw_vs_rocq(mlw_float, rocq_float) == []

    mlw_math = _single_decl_mlw(
        "ExpLog",
        """
  axiom Exp_sum : forall x y:real. exp (x+y) = exp x * exp y
  axiom log_increasing : forall x y. 0.0 < x <= y -> log(x) <= log(y)
  lemma Pow_half: forall x:real. x > 0.0 -> pow x 0.5 = sqrt x
  lemma pow_from_int: forall x y: int. Int.(<) 0 x -> Int.(<=) 0 y ->
    pow (from_int x) (from_int y) = from_int (power x y)
""",
        file_name="cmath.mlw",
    )
    rocq_math = parse_rocq_text(
        r"""
Module ExpLog.
  Theorem Exp_sum : forall x y : R, (exp (x + y) = exp x * exp y)%R.
  Proof. auto. Qed.

  Theorem log_increasing : forall x y : R, (0 < x /\ x <= y)%R -> (ln x <= ln y)%R.
  Proof. auto. Qed.

  Lemma Pow_half : forall x : R, (0 < x)%R -> pow x (/ 2)%R = sqrt x.
  Proof. auto. Qed.

  Lemma pow_from_int : forall x y : Z, (0 < x)%Z -> (0 <= y)%Z ->
    pow (IZR x) (IZR y) = IZR (Z.pow x y).
  Proof. auto. Qed.
End ExpLog.
""",
        "CmathRealization.v",
    )
    assert audit_pair_mlw_vs_rocq(mlw_math, rocq_math) == []


@pytest.mark.unit
def test_positive_rocq_match_mem_bytes_and_sequences() -> None:
    mlw_le = _single_decl_mlw(
        "RWBytes",
        """
  function bread_32bits (b: block 'a) (o: int) : seq 'a =
    (S.L.Cons M.(b[o  ])
    (S.L.Cons M.(b[o+1])
    (S.L.Cons M.(b[o+2])
    (S.L.Cons M.(b[o+3]) S.L.Nil))))

  lemma bread_32bits_bwrite_32bits_eq:
    forall b: block 'a, o: int, s: seq 'a [bread_32bits (bwrite_32bits b o s) o].
    S.length s = 4 -> bread_32bits (bwrite_32bits b o s) o = s
""",
        container_kind="module",
        file_name="membytes_le.mlw",
    )
    rocq_le = parse_rocq_text(
        """
Module RWBytes.
  Definition bread_32bits {A : Type} (b : block A) (o : Z) : seq A :=
    Cons (M.get b o) (Cons (M.get b (o + 1)) (Cons (M.get b (o + 2)) (Cons (M.get b (o + 3)) Nil))).

  Theorem bread_32bits_bwrite_32bits_eq :
    forall (A : Type) (b : block A) (o : Z) (s : seq A),
    length s = 4%Z -> bread_32bits (bwrite_32bits b o s) o = s.
  Proof. auto. Qed.
End RWBytes.
""",
        "MemBytesLERealization.v",
    )
    assert audit_pair_mlw_vs_rocq(mlw_le, rocq_le) == []

    # Sequences + keyword collision `_why3` fallback + `let rec lemma`
    mlw_seq = _single_decl_mlw(
        "Seq",
        """
  let rec lemma extensivity (a b : seq 'a)
    requires { a == b }
    ensures { a = b }
    variant { a, b }
  = ()

  goal split: forall u : seq 'a, i.
    0 <= i <= u -> u[..i] ++ u[i..] = u
    by u[..i] ++ u[i..] == u
""",
        container_kind="module",
        file_name="sequence.mlw",
    )
    rocq_seq = parse_rocq_text(
        r"""
Module Seq.
  Theorem extensivity : forall (A : Type) (a b : seq A), seq_eq a b -> a = b.
  Proof. auto. Qed.

  Theorem split_why3 : forall (A : Type) (u : seq A) (i : Z),
    (0 <= i /\ i <= length u)%Z -> concat (prefix u i) (suffix u i) = u.
  Proof. auto. Qed.
End Seq.
""",
        "SequenceRealization.v",
    )
    assert audit_pair_mlw_vs_rocq(mlw_seq, rocq_seq) == []


@pytest.mark.unit
def test_real_rocq_realizations_match_all_12_canonical_mlw() -> None:
    """Verify 100% 1:1 structural match against the real Wave 1 Rocq 9.2 realizations."""
    rocq_root = Path(__file__).resolve().parents[1] / "rocq"
    report = audit_mlw_against_rocq(CANONICAL_MLW_DIR, rocq_root)
    assert report.ok, f"Unexpected real Rocq drift findings: {report.findings}"
    assert report.files_checked == 12
    assert report.obligations_checked == 1104
    assert report.definitions_checked == 419
    assert report.error_count == 0


# ---------------------------------------------------------------------------
# 3. >= 13 Adversarial Mutation Tests (100% Fail-Closed Rejection)
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_adversarial_01_dropped_is_finite_guard_cfloat(tmp_path: Path) -> None:
    """Case 1: Dropping `is_finite_f32` guard from `cfloat.mlw:f32_to_f64` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cfloat.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "is_finite_f32 f -> of_f32 f <> 0.0 -> to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f",
        "of_f32 f <> 0.0 -> to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.category == "obligation_structural_drift" and f.symbol == "f32_to_f64" and "is_finite_f32" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_02_dropped_nonzero_signed_zero_guard_cfloat(tmp_path: Path) -> None:
    """Case 2: Dropping `of_f32 f <> 0.0` signed-zero guard in `cfloat.mlw` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cfloat.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "is_finite_f32 f -> of_f32 f <> 0.0 -> to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f",
        "is_finite_f32 f -> to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.category == "obligation_structural_drift" and f.symbol == "f32_to_f64" and "nonzero_guard" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_03_dropped_overflow_guard_and_clamping_cfloat(tmp_path: Path) -> None:
    """Case 3: Dropping RNE overflow guard on `to_f32_plus_infinity` or `round_float` clamping fails closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cfloat.mlw"
    text = p.read_text(encoding="utf-8")
    # 3a: Revert #164/#166 overflow guard `F32.round Rounding.RNE x >. F32.max_real` -> `x >. F32.max_real`
    mutated = text.replace(
        "F32.round Rounding.RNE x >. F32.max_real -> is_positive_infinite_f32 (to_f32 x)",
        "x >. F32.max_real -> is_positive_infinite_f32 (to_f32 x)",
    )
    # 3b: Drop RTZ/RTN clamping inside `round_float`
    mutated = mutated.replace(
        "| Rounding.RTZ | Rounding.RTN -> to_f32 F32.max_real",
        "| Rounding.RTZ -> to_f32 rr",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.symbol == "to_f32_plus_infinity" and f.category == "obligation_structural_drift" for f in report.findings
    )
    assert any(f.symbol == "round_float" and f.category == "definition_structural_drift" for f in report.findings)


@pytest.mark.unit
def test_adversarial_04_dropped_nan_sign_constructor_and_altered_sign_predicate(tmp_path: Path) -> None:
    """Case 4: Dropping `NaN_Sign` constructor or altering `positive_f32_sign` predicate fails closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cfloat.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "type sign = Positive | Negative | NaN_Sign",
        "type sign = Positive | Negative",
    ).replace(
        "F32.is_positive f <-> sign_f32 f = Positive",
        "F32.is_negative f <-> sign_f32 f = Positive",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.symbol == "sign" and f.category == "definition_structural_drift" and "constructors mismatch" in f.message
        for f in report.findings
    )
    assert any(f.symbol == "positive_f32_sign" and f.category == "obligation_structural_drift" for f in report.findings)


@pytest.mark.unit
def test_adversarial_05_swapped_le_be_byte_order_rwbytes(tmp_path: Path) -> None:
    """Case 5: Swapping LE/BE byte order in `membytes_le.mlw` (`RWBytes`) must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "membytes_le.mlw"
    text = p.read_text(encoding="utf-8")
    le_read32 = (
        "  function bread_32bits (b: block 'a) (o: int) : seq 'a =\n"
        "    (S.L.Cons M.(b[o  ])\n"
        "    (S.L.Cons M.(b[o+1])\n"
        "    (S.L.Cons M.(b[o+2])\n"
        "    (S.L.Cons M.(b[o+3]) S.L.Nil))))"
    )
    be_read32 = (
        "  function bread_32bits (b: block 'a) (o: int) : seq 'a =\n"
        "    (S.L.Cons M.(b[o+3])\n"
        "    (S.L.Cons M.(b[o+2])\n"
        "    (S.L.Cons M.(b[o+1])\n"
        "    (S.L.Cons M.(b[o  ]) S.L.Nil))))"
    )
    assert le_read32 in text
    p.write_text(text.replace(le_read32, be_read32, 1), encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.file == "membytes_le.mlw"
        and f.theory == "RWBytes"
        and f.symbol == "bread_32bits"
        and "byte_offsets mismatch" in f.message
        for f in report.findings
    )

    # Also verify cross-language Rocq LE definition rejects BE MLW!
    mutated_mlw = parse_mlw_file(p)
    rocq_le = parse_rocq_text(
        """
Module RWBytes.
  Definition bread_32bits {A : Type} (b : block A) (o : Z) : seq A :=
    Cons (M.get b o) (Cons (M.get b (o + 1)) (Cons (M.get b (o + 2)) (Cons (M.get b (o + 3)) Nil))).
End RWBytes.
""",
        "MemBytesLERealization.v",
    )
    pair_findings = audit_pair_mlw_vs_rocq(mutated_mlw, rocq_le)
    assert any(
        f.category == "rocq_definition_mismatch" and f.symbol == "bread_32bits" and "byte_offsets mismatch" in f.message
        for f in pair_findings
    )


@pytest.mark.unit
def test_adversarial_06_reverted_282_memcpy_bug(tmp_path: Path) -> None:
    """Case 6: Reverting #282 `psrc.offset + size` -> `size` in `membytes_le.mlw` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "membytes_le.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "(to_seq msrc[psrc.base] psrc.offset (psrc.offset + size))",
        "(to_seq msrc[psrc.base] psrc.offset size)",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.file == "membytes_le.mlw"
        and f.theory == "MemBytes"
        and f.symbol == "memcpy"
        and "field_accesses mismatch" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_07_weakened_shift_bound_cbits(tmp_path: Path) -> None:
    """Case 7: Dropping `0 <= n` or changing `<` to `<=` in `cbits.mlw` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cbits.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "0<=n -> 0<=m -> m< n -> not (bit_test (lsl x n) m)",
        "0<=m -> m<= n -> not (bit_test (lsl x n) m)",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.file == "cbits.mlw"
        and f.symbol == "lsl_extraction_inf"
        and "comparisons mismatch" in f.message
        and "implication_count mismatch" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_08_stray_unsound_axiom_cint(tmp_path: Path) -> None:
    """Case 8: Injecting stray `axiom bogus : false` into `cint.mlw` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cint.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace("  lemma is_bool0: is_bool(0)", "  axiom bogus : false\n  lemma is_bool0: is_bool(0)")
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(f.category == "stray_obligation" and f.symbol == "bogus" for f in report.findings)


@pytest.mark.unit
def test_adversarial_09_renamed_predicate_memaddr(tmp_path: Path) -> None:
    """Case 9: Altering `separated` -> `included` in `memaddr.mlw` must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "memaddr.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "separated p lp q lq <-> separated q lq p lp",
        "separated p lp q lq <-> included q lq p lp",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.file == "memaddr.mlw"
        and f.symbol == "separated_sym"
        and "guards mismatch" in f.message
        and "symbols mismatch" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_10_dropped_quantifier_or_changed_binder_type_cmath(tmp_path: Path) -> None:
    """Case 10: Changing `int` -> `real` binder type or dropping quantifier in `cmath.mlw` fails closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cmath.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "lemma pow_from_int: forall x y: int.",
        "lemma pow_from_int: forall x y: real.",
    ).replace(
        "axiom Exp_sum : forall x y:real. exp (x+y) = exp x * exp y",
        "axiom Exp_sum : forall x:real. exp (x+x) = exp x * exp x",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(f.symbol == "pow_from_int" and "binder_type" in f.message for f in report.findings)
    assert any(f.symbol == "Exp_sum" and "quantifier_count mismatch" in f.message for f in report.findings)


@pytest.mark.unit
def test_adversarial_11_altered_numeric_constant_cint_and_cbits(tmp_path: Path) -> None:
    """Case 11: Altering numeric constants (`0x100` -> `0x80` in `cint.mlw`, `255` -> `127` in `cbits.mlw`) fails closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p_cint = mlw_dir / "cint.mlw"
    t_cint = p_cint.read_text(encoding="utf-8")
    p_cint.write_text(
        t_cint.replace("let constant max_uint8:  int = 0x100", "let constant max_uint8:  int = 0x80"),
        encoding="utf-8",
    )
    p_cbits = mlw_dir / "cbits.mlw"
    t_cbits = p_cbits.read_text(encoding="utf-8")
    p_cbits.write_text(
        t_cbits.replace("is_uint8 x -> land 255 x = x", "is_uint8 x -> land 127 x = x"),
        encoding="utf-8",
    )

    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    assert any(
        f.file == "cint.mlw" and f.symbol == "max_uint8" and "numeric_constants mismatch" in f.message
        for f in report.findings
    )
    assert any(
        f.file == "cbits.mlw" and f.symbol == "land_uint8_mask" and "numeric_constants mismatch" in f.message
        for f in report.findings
    )


@pytest.mark.unit
def test_adversarial_12_rocq_admitted_and_injected_axiom_rejected() -> None:
    """Case 12: `Admitted.`, `admit.` tactic, and injected `Axiom`/`Parameter` in Rocq must fail closed."""
    mlw = _single_decl_mlw(
        "Cdiv",
        """
  lemma cdiv_neutral : forall a:int [div a 1]. div a 1 = a
  lemma cdiv_inv : forall a:int [div a a]. a<>0 -> div a a = 1
""",
        container_kind="module",
        file_name="cdiv.mlw",
    )

    # 12a: Admitted. instead of Qed.
    rocq_admitted = parse_rocq_text(
        """
Module Cdiv.
  Theorem cdiv_neutral : forall a : Z, div a 1 = a.
  Proof. Admitted.
  Theorem cdiv_inv : forall a : Z, a <> 0 -> div a a = 1.
  Proof. auto. Qed.
End Cdiv.
""",
        "CdivRealization.v",
    )
    findings_a = audit_pair_mlw_vs_rocq(mlw, rocq_admitted)
    assert any(f.category == "rocq_forbidden_construct" and f.symbol == "cdiv_neutral" for f in findings_a)
    assert any(f.category == "unproved_rocq_theorem" and f.symbol == "cdiv_neutral" for f in findings_a)

    # 12b: Injected Axiom + Parameter + admit tactic
    rocq_axiom = parse_rocq_text(
        """
Module Cdiv.
  Axiom sneaky_cheat : False.
  Parameter hidden_oracle : Z -> Z.
  Theorem cdiv_neutral : forall a : Z, div a 1 = a.
  Proof. admit. Qed.
  Theorem cdiv_inv : forall a : Z, a <> 0 -> div a a = 1.
  Proof. auto. Qed.
End Cdiv.
""",
        "CdivRealization.v",
    )
    findings_b = audit_pair_mlw_vs_rocq(mlw, rocq_axiom)
    forbidden_syms = {f.symbol for f in findings_b if f.category == "rocq_forbidden_construct"}
    assert {"sneaky_cheat", "hidden_oracle", "cdiv_neutral"} <= forbidden_syms


@pytest.mark.unit
def test_adversarial_13_issue_441_unguarded_real_0_is_zero_cfloat(tmp_path: Path) -> None:
    """Case 13 (#441): Reverting `real_0_is_zero_f32/f64` to unguarded host cfloat.mlw must fail closed."""
    mlw_dir = _copy_canonical_dir(tmp_path)
    p = mlw_dir / "cfloat.mlw"
    text = p.read_text(encoding="utf-8")
    mutated = text.replace(
        "lemma real_0_is_zero_f32: forall f:f32. is_finite_f32 f -> 0.0 = of_f32 f -> F32.is_zero f",
        "lemma real_0_is_zero_f32: forall f:f32. 0.0 = of_f32 f -> F32.is_zero f",
    ).replace(
        "lemma real_0_is_zero_f64: forall f:f64. is_finite_f64 f -> 0.0 = of_f64 f -> F64.is_zero f",
        "lemma real_0_is_zero_f64: forall f:f64. 0.0 = of_f64 f -> F64.is_zero f",
    )
    assert mutated != text
    p.write_text(mutated, encoding="utf-8")

    # Manifest check rejects both unguarded lemmas
    report = audit_mlw_against_manifest(mlw_dir, check_sha256=False)
    assert report.ok is False
    drifted_syms = {f.symbol for f in report.findings if f.category == "obligation_structural_drift"}
    assert {"real_0_is_zero_f32", "real_0_is_zero_f64"} <= drifted_syms

    # Cross-language Rocq check against guarded CfloatRealization.v also rejects unguarded MLW
    mlw_buggy = _single_decl_mlw(
        "Cfloat",
        "  lemma real_0_is_zero_f32: forall f:f32. 0.0 = of_f32 f -> F32.is_zero f",
        file_name="cfloat.mlw",
    )
    rocq_guarded = parse_rocq_text(
        """
Module Cfloat.
  Lemma real_0_is_zero_f32 : forall f : f32, is_finite_f32 f -> 0%R = of_f32 f -> F32_is_zero f.
  Proof. auto. Qed.
End Cfloat.
""",
        "CfloatRealization.v",
    )
    pair_findings = audit_pair_mlw_vs_rocq(mlw_buggy, rocq_guarded)
    assert any(
        f.category == "rocq_structural_mismatch" and f.symbol == "real_0_is_zero_f32" and "is_finite_f32" in f.message
        for f in pair_findings
    )


# ---------------------------------------------------------------------------
# 4. Un-promoted membytes_{le,be}.mlw (#282) + unguarded cfloat.mlw (#441)
#    live drift detection & CLI JSON output
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_unpromoted_membytes_and_host_drift_detection(tmp_path: Path) -> None:
    """Detect synthetic un-promoted 103,722 B membytes_{le,be}.mlw (#282) and #441 cfloat drift."""
    live_sim = _copy_canonical_dir(tmp_path)
    for fname in ("membytes_le.mlw", "membytes_be.mlw"):
        p = live_sim / fname
        t = p.read_text(encoding="utf-8")
        t = t.replace(
            "    (* Verified drop-in (WpRegionWhy3_core, issue #282): end index is psrc.offset + size. *)\n"
            "    set mtgt ptgt.base (bwrite_seq (get mtgt ptgt.base) ptgt.offset (to_seq msrc[psrc.base] psrc.offset (psrc.offset + size)))",
            "    set mtgt ptgt.base (bwrite_seq (get mtgt ptgt.base) ptgt.offset (to_seq msrc[psrc.base] psrc.offset size))",
        )
        t = t.replace("(ac.offset + size)", "size")
        p.write_text(t, encoding="utf-8")

    report = audit_live_host_mlw(live_mlw_dir=live_sim)
    assert report.ok is False
    assert any(f.file == "membytes_le.mlw" and f.symbol == "memcpy" for f in report.findings)
    assert any(f.file == "membytes_be.mlw" and f.symbol == "memcpy" for f in report.findings)
    assert any(f.file == "membytes_le.mlw" and f.category == "sha256_drift" for f in report.findings)
    assert any(f.file == "membytes_be.mlw" and f.category == "sha256_drift" for f in report.findings)

    # If the real live host repo exists on this machine, verify all 11 non-cbits files
    # (including #441 cfloat.mlw and #282 membytes_{le,be}.mlw) are synced clean;
    # cbits.mlw may lag until Wave 2 promotes land_nonneg_bound{,_bis} into frama-c-verified.
    if DEFAULT_LIVE_HOST_MLW_DIR.is_dir():
        live_report = audit_live_host_mlw(DEFAULT_LIVE_HOST_MLW_DIR)
        live_files_with_errors = {f.file for f in live_report.findings}
        assert live_files_with_errors <= {"cbits.mlw"}
        for fname in ("cfloat.mlw", "membytes_le.mlw", "membytes_be.mlw"):
            assert live_report.per_file_summary[fname]["ok"] is True
            assert live_report.per_file_summary[fname]["sha256_match"] is True


@pytest.mark.unit
def test_cli_audit_json_output_pass_and_fail(tmp_path: Path) -> None:
    out_pass = tmp_path / "audit_pass.json"
    rc_pass = cli_main(["audit", "--mlw-dir", str(CANONICAL_MLW_DIR), "--json-out", str(out_pass)])
    assert rc_pass == 0
    data_pass = json.loads(out_pass.read_text(encoding="utf-8"))
    assert data_pass["ok"] is True
    assert data_pass["obligations_checked"] == 1104
    assert data_pass["error_count"] == 0

    mut_dir = _copy_canonical_dir(tmp_path)
    p = mut_dir / "cdiv.mlw"
    p.write_text(p.read_text(encoding="utf-8").replace("d <> 0 ->", ""), encoding="utf-8")
    out_fail = tmp_path / "audit_fail.json"
    rc_fail = cli_main(["audit", "--mlw-dir", str(mut_dir), "--no-sha256", "--json-out", str(out_fail)])
    assert rc_fail == 1
    data_fail = json.loads(out_fail.read_text(encoding="utf-8"))
    assert data_fail["ok"] is False
    assert data_fail["error_count"] >= 1


@pytest.mark.unit
def test_compare_fingerprints_strict_lt_vs_le() -> None:
    mlw_lt = _single_decl_mlw("T", "  axiom a : forall x:int. 0 < x -> x <> 0")
    mlw_le = _single_decl_mlw("T", "  axiom a : forall x:int. 0 <= x -> x <> 0")
    diffs = compare_fingerprints(mlw_lt.obligations[0].fingerprint, mlw_le.obligations[0].fingerprint, cross_lang=True)
    assert diffs
    assert any("comparisons mismatch" in d for d in diffs)
