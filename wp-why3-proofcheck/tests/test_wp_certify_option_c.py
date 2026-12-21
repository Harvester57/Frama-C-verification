"""Unit, CLI, and integration tests for Option C1 + C2 in ``wp-why3-proofcheck``.

Covers:
1. CLI subcommands ``export-rocq-skeleton`` and ``verify-rocq-proof`` (valid, tampered,
   mismatched SHA-256 / theorem name, malformed JSON) plus ``--rocq-proofs-dir`` and
   ``--strategy-policy`` flags on ``certify``, ``certify-wp-out``, and ``stress-external``.
2. Zero-trust external Rocq proof indexing & replay in ``certify_wp_out_dir``:
   - Valid manual proof increments ``vcs_tier1_rocq`` and ``vcs_tier1_rocq_manual``,
     populates ``manual_rocq_proofs``, records ``proof_origin="external_rocq_verified"``
     and ``winning_strategy="external_rocq_manual"``.
   - Never trusts cached ``"ok": true`` fields; always invokes ``verify_external_rocq_proof``.
   - Tampered/invalid manual proof logs warning and falls through cleanly to Tier-1/Tier-2.
3. Strategy selector telemetry (``strategy_policy``, ``selector_overhead_ms_total``,
   ``tier1_skipped_unsupported``, ``winning_strategy_counts``), Tier-1 strategy ordering,
   short-circuit on translation failure, and static-blocker skip.
4. Live ``coqc`` end-to-end replay for ``export-rocq-skeleton``, ``verify-rocq-proof``,
   and ``certify_wp_out_dir`` on an inductive-lemma VC (skipped on hosts without ``coqc``).
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH  # noqa: E402
from smt_cert import wp_certify  # noqa: E402
from smt_cert.vc_to_rocq import (  # noqa: E402
    ExternalRocqProofResult,
    export_rocq_skeleton,
)
from smt_cert.wp_certify import (  # noqa: E402
    _resolve_wave1_rocq_libs,
    certify_wp_out_dir,
    load_external_rocq_proof_index,
)

ROCQ_ROOT = PROJECT_ROOT / "rocq"
HAS_COQC = shutil.which("coqc") is not None

_SMT2_LIA = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int) (y Int))
      (=>
        (and (is_sint32 x) (is_sint32 y) (<= 0 x) (<= 0 y) (<= (+ x y) 1000))
        (is_sint32 (+ x y))))))
(check-sat)
"""

_SMT2_INDUCTIVE = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((n Int))
      (=>
        (<= 0 n)
        (exists ((q Int)) (= (* n (+ n 1)) (* 2 q)))))))
(check-sat)
"""

_SMT2_BITVEC_BLOCKED = """\
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x (_ BitVec 32)))
      (= (bvadd x #x00000000) x))))
(check-sat)
"""

_INDUCTIVE_HELPER_BLOCK = """\
Fixpoint wp_tri_nat (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => Z.of_nat (S k') + wp_tri_nat k'
  end.

Lemma wp_tri_nat_double : forall k : nat,
  2 * wp_tri_nat k = Z.of_nat k * (Z.of_nat k + 1).
Proof.
  induction k as [| k' IH].
  - cbn [wp_tri_nat]. lia.
  - cbn [wp_tri_nat]. rewrite Z.mul_add_distr_l, IH, !Nat2Z.inj_succ. unfold Z.succ. ring.
Qed.
"""

_INDUCTIVE_PROOF_BODY = """\
intros n Hn.
exists (wp_tri_nat (Z.to_nat n)).
pose proof (wp_tri_nat_double (Z.to_nat n)) as Htri.
rewrite Z2Nat.id in Htri by lia.
nia.
"""


def _run_smt_cert(*args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    existing_pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{PROJECT_ROOT}{os.pathsep}{existing_pp}" if existing_pp else str(PROJECT_ROOT)
    env["PYTHONIOENCODING"] = "utf-8"
    return subprocess.run(
        [sys.executable, "-m", "smt_cert", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
        check=False,
    )


def _make_fake_precompiled_rocq_root(tmp_path: Path) -> Path:
    fake_rocq = tmp_path / "rocq_precompiled"
    shutil.copytree(ROCQ_ROOT, fake_rocq)
    for sub in ("realizations_int_mem", "realizations_float_math"):
        vo_dir = fake_rocq / sub / "_build" / "default"
        vo_dir.mkdir(parents=True, exist_ok=True)
        (vo_dir / "Dummy.vo").write_bytes(b"VO_STUB")
    return fake_rocq


# ---------------------------------------------------------------------------
# 1. CLI Subcommands & Flag Surface
# ---------------------------------------------------------------------------


def test_cli_help_lists_option_c_commands_and_flags() -> None:
    top = _run_smt_cert("--help")
    assert top.returncode == 0, top.stderr
    assert "export-rocq-skeleton" in top.stdout
    assert "verify-rocq-proof" in top.stdout

    for subcmd in ("certify", "certify-wp-out", "stress-external"):
        h = _run_smt_cert(subcmd, "--help")
        assert h.returncode == 0, h.stderr
        assert "--rocq-proofs-dir" in h.stdout, f"Missing --rocq-proofs-dir on {subcmd}"
        assert "--strategy-policy" in h.stdout, f"Missing --strategy-policy on {subcmd}"

    skel_h = _run_smt_cert("export-rocq-skeleton", "--help")
    assert skel_h.returncode == 0, skel_h.stderr
    for flag in ("--smt2", "--out-v", "--out-json", "--vc-name"):
        assert flag in skel_h.stdout

    ver_h = _run_smt_cert("verify-rocq-proof", "--help")
    assert ver_h.returncode == 0, ver_h.stderr
    for flag in (
        "--smt2",
        "--proof-json",
        "--rocq-root",
        "--out-json",
        "--coqc-timeout",
        "--int-mem-vo",
        "--float-math-vo",
    ):
        assert flag in ver_h.stdout


def test_cli_export_rocq_skeleton_valid_and_invalid(tmp_path: Path) -> None:
    smt_path = tmp_path / "tri_even_Why3_CVC5_1_5_0.smt2"
    smt_path.write_text(_SMT2_INDUCTIVE, encoding="utf-8", newline="\n")
    out_v = tmp_path / "skel" / "tri_even.v"
    out_json = tmp_path / "skel" / "tri_even.json"

    proc = _run_smt_cert(
        "export-rocq-skeleton",
        "--smt2",
        str(smt_path),
        "--out-v",
        str(out_v),
        "--out-json",
        str(out_json),
    )
    assert proc.returncode == 0, proc.stderr
    assert out_v.is_file() and out_json.is_file()
    assert b"\r\n" not in out_v.read_bytes()
    assert b"\r\n" not in out_json.read_bytes()

    data = json.loads(out_json.read_text(encoding="utf-8"))
    expected_sha = hashlib.sha256(_SMT2_INDUCTIVE.encode("utf-8")).hexdigest()
    assert data["ok"] is True
    assert data["vc_name"] == "tri_even"
    assert data["theorem_name"] == "vc_tri_even"
    assert data["smt2_sha256"] == expected_sha
    assert data["metadata"]["smt2_sha256"] == expected_sha
    assert "Theorem vc_tri_even :" in out_v.read_text(encoding="utf-8")

    # Invalid SMT2 fails closed with rc=1 and does not write --out-v
    bad_smt = tmp_path / "bad.smt2"
    bad_smt.write_text("(set-logic ALL)\n(check-sat)\n", encoding="utf-8", newline="\n")
    bad_v = tmp_path / "bad.v"
    bad_json = tmp_path / "bad.json"
    proc_bad = _run_smt_cert(
        "export-rocq-skeleton",
        "--smt2",
        str(bad_smt),
        "--out-v",
        str(bad_v),
        "--out-json",
        str(bad_json),
        "--vc-name",
        "bad_goal",
    )
    assert proc_bad.returncode == 1
    assert not bad_v.exists()
    bad_data = json.loads(bad_json.read_text(encoding="utf-8"))
    assert bad_data["ok"] is False
    assert bad_data["error"]


def test_cli_verify_rocq_proof_rejects_malformed_and_mismatched_offline(tmp_path: Path) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    int_vo = fake_rocq / "realizations_int_mem" / "_build" / "default"
    flt_vo = fake_rocq / "realizations_float_math" / "_build" / "default"

    smt_path = tmp_path / "tri_even_Why3_CVC5.smt2"
    smt_path.write_text(_SMT2_INDUCTIVE, encoding="utf-8", newline="\n")
    sha = hashlib.sha256(_SMT2_INDUCTIVE.encode("utf-8")).hexdigest()

    # 1. Missing required key -> rc=1
    bad_json_file = tmp_path / "missing_keys.json"
    bad_json_file.write_text(json.dumps({"smt2_sha256": sha}), encoding="utf-8")
    verdict_missing = tmp_path / "verdict_missing.json"
    proc_miss = _run_smt_cert(
        "verify-rocq-proof",
        "--smt2",
        str(smt_path),
        "--proof-json",
        str(bad_json_file),
        "--rocq-root",
        str(fake_rocq),
        "--int-mem-vo",
        str(int_vo),
        "--float-math-vo",
        str(flt_vo),
        "--out-json",
        str(verdict_missing),
    )
    assert proc_miss.returncode == 1
    assert json.loads(verdict_missing.read_text(encoding="utf-8"))["stage_failed"] == "invalid_proof_json"

    # 2. Mismatched SHA-256 -> rc=1 (caught before coqc!)
    wrong_sha_file = tmp_path / "wrong_sha.json"
    wrong_sha_file.write_text(
        json.dumps(
            {
                "vc_name": "tri_even",
                "smt2_sha256": "0" * 64,
                "theorem_name": "vc_tri_even",
                "helper_block": "",
                "proof_body": "intros. lia.",
            }
        ),
        encoding="utf-8",
    )
    verdict_sha = tmp_path / "verdict_sha.json"
    proc_sha = _run_smt_cert(
        "verify-rocq-proof",
        "--smt2",
        str(smt_path),
        "--proof-json",
        str(wrong_sha_file),
        "--rocq-root",
        str(fake_rocq),
        "--int-mem-vo",
        str(int_vo),
        "--float-math-vo",
        str(flt_vo),
        "--out-json",
        str(verdict_sha),
    )
    assert proc_sha.returncode == 1
    v_sha = json.loads(verdict_sha.read_text(encoding="utf-8"))
    assert v_sha["ok"] is False
    assert v_sha["stage_failed"] == "smt2_sha256_mismatch"

    # 3. Forbidden Admitted in proof_body -> rc=1 (caught by fragment_hygiene before coqc!)
    tampered_file = tmp_path / "tampered.json"
    tampered_file.write_text(
        json.dumps(
            {
                "vc_name": "tri_even",
                "smt2_sha256": sha,
                "theorem_name": "vc_tri_even",
                "helper_block": "",
                "proof_body": "admit.",
                "ok": True,  # cached lie must be ignored
            }
        ),
        encoding="utf-8",
    )
    verdict_tamp = tmp_path / "verdict_tamp.json"
    proc_tamp = _run_smt_cert(
        "verify-rocq-proof",
        "--smt2",
        str(smt_path),
        "--proof-json",
        str(tampered_file),
        "--rocq-root",
        str(fake_rocq),
        "--int-mem-vo",
        str(int_vo),
        "--float-math-vo",
        str(flt_vo),
        "--out-json",
        str(verdict_tamp),
    )
    assert proc_tamp.returncode == 1
    v_tamp = json.loads(verdict_tamp.read_text(encoding="utf-8"))
    assert v_tamp["ok"] is False
    assert v_tamp["stage_failed"] == "fragment_hygiene"

    # 4. Forged vc_name (even with matching forged theorem_name) -> rc=1, stage_failed=vc_name_mismatch
    for forged_vc, forged_thm in (
        ("forged_vc", "vc_forged_vc"),
        ("", "vc_tri_even"),
        (123, "vc_tri_even"),
    ):
        forged_vc_file = tmp_path / f"forged_vc_{type(forged_vc).__name__}_{forged_vc}.json"
        forged_vc_file.write_text(
            json.dumps(
                {
                    "vc_name": forged_vc,
                    "smt2_sha256": sha,
                    "theorem_name": forged_thm,
                    "helper_block": _INDUCTIVE_HELPER_BLOCK,
                    "proof_body": _INDUCTIVE_PROOF_BODY,
                }
            ),
            encoding="utf-8",
        )
        verdict_fvc = tmp_path / f"verdict_fvc_{type(forged_vc).__name__}_{forged_vc}.json"
        proc_fvc = _run_smt_cert(
            "verify-rocq-proof",
            "--smt2",
            str(smt_path),
            "--proof-json",
            str(forged_vc_file),
            "--rocq-root",
            str(fake_rocq),
            "--int-mem-vo",
            str(int_vo),
            "--float-math-vo",
            str(flt_vo),
            "--out-json",
            str(verdict_fvc),
        )
        assert proc_fvc.returncode == 1
        v_fvc = json.loads(verdict_fvc.read_text(encoding="utf-8"))
        assert v_fvc["ok"] is False
        assert v_fvc["vc_name"] == "tri_even"
        assert v_fvc["stage_failed"] == "vc_name_mismatch"

    # 5. Forged theorem_name (with matching or omitted vc_name) -> rc=1, stage_failed=theorem_name_mismatch
    forged_thm_cases: tuple[tuple[str | None, Any], ...] = (
        ("tri_even", "vc_forged_thm"),
        (None, "vc_forged_thm"),
        ("tri_even", ""),
        ("tri_even", 99),
    )
    for idx_t, (vc_field, forged_thm_val) in enumerate(forged_thm_cases):
        payload_thm: dict[str, Any] = {
            "smt2_sha256": sha,
            "theorem_name": forged_thm_val,
            "helper_block": _INDUCTIVE_HELPER_BLOCK,
            "proof_body": _INDUCTIVE_PROOF_BODY,
        }
        if vc_field is not None:
            payload_thm["vc_name"] = vc_field
        forged_thm_file = tmp_path / f"forged_thm_{idx_t}.json"
        forged_thm_file.write_text(json.dumps(payload_thm), encoding="utf-8")
        verdict_fthm = tmp_path / f"verdict_fthm_{idx_t}.json"
        proc_fthm = _run_smt_cert(
            "verify-rocq-proof",
            "--smt2",
            str(smt_path),
            "--proof-json",
            str(forged_thm_file),
            "--rocq-root",
            str(fake_rocq),
            "--int-mem-vo",
            str(int_vo),
            "--float-math-vo",
            str(flt_vo),
            "--out-json",
            str(verdict_fthm),
        )
        assert proc_fthm.returncode == 1
        v_fthm = json.loads(verdict_fthm.read_text(encoding="utf-8"))
        assert v_fthm["ok"] is False
        assert v_fthm["vc_name"] == "tri_even"
        assert v_fthm["stage_failed"] == "theorem_name_mismatch"


# ---------------------------------------------------------------------------
# 2. Manual Rocq Proof Index, Zero-Trust Replay, & Fallback
# ---------------------------------------------------------------------------


def test_load_external_rocq_proof_index_ignores_invalid_and_cached_verdicts(tmp_path: Path) -> None:
    proofs_dir = tmp_path / "proofs"
    (proofs_dir / "nested").mkdir(parents=True)

    sha = hashlib.sha256(_SMT2_INDUCTIVE.encode("utf-8")).hexdigest()
    (proofs_dir / "nested" / "good.json").write_text(
        json.dumps(
            {
                "vc_relpath": "typed/tri_even_Why3_CVC5.smt2",
                "vc_name": "tri_even",
                "smt2_sha256": sha,
                "theorem_name": "vc_tri_even",
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
                "ok": True,
                "assumption_class": "closed",
            }
        ),
        encoding="utf-8",
    )
    (proofs_dir / "broken.json").write_text("{invalid json", encoding="utf-8")
    (proofs_dir / "non_proof.json").write_text(json.dumps({"hello": "world"}), encoding="utf-8")

    idx = load_external_rocq_proof_index(proofs_dir)
    assert list(idx.keys()) == [sha]
    assert len(idx[sha]) == 1
    entry = idx[sha][0]
    assert "ok" not in entry
    assert "assumption_class" not in entry
    assert entry["vc_name"] == "tri_even"
    assert entry["theorem_name"] == "vc_tri_even"
    assert load_external_rocq_proof_index(None) == {}
    assert load_external_rocq_proof_index(tmp_path / "missing_dir") == {}


def test_certify_wp_out_manual_proof_replay_and_fallback(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    smt_ind = wp_out / "typed" / "tri_even_Why3_CVC5.smt2"
    smt_lia = wp_out / "typed" / "lin_add_Why3_CVC5.smt2"
    smt_bv = wp_out / "typed" / "bv_ops_Why3_CVC5.smt2"
    smt_ind.write_text(_SMT2_INDUCTIVE, encoding="utf-8", newline="\n")
    smt_lia.write_text(_SMT2_LIA, encoding="utf-8", newline="\n")
    smt_bv.write_text(_SMT2_BITVEC_BLOCKED, encoding="utf-8", newline="\n")

    sha_ind = hashlib.sha256(_SMT2_INDUCTIVE.encode("utf-8")).hexdigest()
    sha_lia = hashlib.sha256(_SMT2_LIA.encode("utf-8")).hexdigest()

    proofs_dir = tmp_path / "rocq_proofs"
    proofs_dir.mkdir()
    # Valid proof candidate for smt_ind
    (proofs_dir / "tri_even.json").write_text(
        json.dumps(
            {
                "vc_name": "tri_even",
                "smt2_sha256": sha_ind,
                "theorem_name": "vc_tri_even",
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
            }
        ),
        encoding="utf-8",
    )
    # Tampered proof candidate for smt_lia (must be rejected with warning and fall back to Tier-1 auto!)
    (proofs_dir / "lin_add_tampered.json").write_text(
        json.dumps(
            {
                "vc_name": "lin_add",
                "smt2_sha256": sha_lia,
                "theorem_name": "vc_lin_add",
                "helper_block": "",
                "proof_body": "admit.",
                "ok": True,
            }
        ),
        encoding="utf-8",
    )

    verify_calls: list[str] = []

    def _mock_verify(
        smt2_text: str,
        vc_name: str,
        helper_block: str,
        proof_body: str,
        int_mem_vo: Path,
        float_math_vo: Path,
        *,
        timeout_sec: int = 30,
        expected_smt2_sha256: str | None = None,
        expected_theorem_name: str | None = None,
    ) -> ExternalRocqProofResult:
        verify_calls.append(vc_name)
        if "admit" in proof_body:
            return ExternalRocqProofResult(
                ok=False,
                vc_name=vc_name,
                theorem_name=expected_theorem_name or f"vc_{vc_name}",
                smt2_sha256=expected_smt2_sha256 or "",
                stage_failed="fragment_hygiene",
                hygiene_violations=("forbidden_external_construct:admit",),
            )
        return ExternalRocqProofResult(
            ok=True,
            vc_name=vc_name,
            theorem_name=expected_theorem_name or f"vc_{vc_name}",
            smt2_sha256=expected_smt2_sha256 or "",
            rocq_sha256="b" * 64,
            assumption_class="closed",
            assumptions=(),
            unexpected_axioms=(),
            elapsed_ms=12.5,
        )

    t1_strategies_seen: list[tuple[str, str]] = []

    def _mock_t1(
        smt2_text: str,
        vc_name: str,
        vc_work_dir: Path,
        int_mem_vo: Path,
        float_math_vo: Path,
        coqc_timeout_sec: int,
        *,
        strategy: str = "default",
    ) -> dict[str, Any]:
        t1_strategies_seen.append((vc_name, strategy))
        return {
            "ok": True,
            "stage": "verified",
            "strategy": strategy,
            "theorem_name": f"vc_{vc_name}",
            "rocq_sha256": "c" * 64,
            "assumption_class": "closed",
            "axioms_used": [],
            "unexpected_axioms": [],
            "admitted_count": 0,
            "error": "",
        }

    def _mock_t2(*_a: Any, **_kw: Any) -> dict[str, Any]:
        return {
            "ok": True,
            "ethos_verdict": "valid",
            "z3_fallback_only": False,
            "cvc5_alf": {"ok": True, "ethos_passed": True},
            "z3_proof": {"ok": True},
            "alt_ergo_verdict": "not_run",
        }

    monkeypatch.setattr(wp_certify, "verify_external_rocq_proof", _mock_verify)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", _mock_t1)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", _mock_t2)

    out_json = tmp_path / "cert_report.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        tier2_fallback_only=True,
        strict=True,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
    )

    assert rc == 0
    assert report["status"] == "certified"
    assert report["strategy_policy"] == "rules"
    assert report["selector_overhead_ms_total"] >= 0.0
    assert report["tier1_skipped_unsupported"] == 1  # bv_ops skipped statically
    assert report["vcs_total"] == 3
    assert report["vcs_tier1_rocq"] == 2  # tri_even (manual) + lin_add (auto fallback)
    assert report["vcs_tier1_rocq_manual"] == 1
    assert report["vcs_tier2_smt"] == 1  # bv_ops
    assert report["vcs_uncertified"] == 0
    assert report["winning_strategy_counts"] == {
        "cvc5_cpc_ethos": 1,
        "external_rocq_manual": 1,
        "rocq_lia": 1,
    }
    assert len(report["manual_rocq_proofs"]) == 1
    mp = report["manual_rocq_proofs"][0]
    assert mp["vc_name"] == "tri_even"
    assert mp["smt2_sha256"] == sha_ind
    assert mp["theorem_name"] == "vc_tri_even"
    assert mp["rocq_sha256"] == "b" * 64
    assert mp["assumption_class"] == "closed"

    # Both indexed proofs were actually re-verified from scratch (never trusted cached ok)
    assert sorted(verify_calls) == ["lin_add", "tri_even"]
    # bv_ops never hit Tier 1; lin_add fell through to Tier 1 rocq_lia
    assert t1_strategies_seen == [("lin_add", "rocq_lia")]

    by_vc = {v["vc_name"]: v for v in report["vcs"]}
    assert by_vc["tri_even"]["proof_origin"] == "external_rocq_verified"
    assert by_vc["tri_even"]["winning_strategy"] == "external_rocq_manual"
    assert by_vc["lin_add"]["proof_origin"] == "auto_rocq"
    assert by_vc["lin_add"]["winning_strategy"] == "rocq_lia"
    assert len(by_vc["lin_add"]["manual_proof_warnings"]) == 1
    assert "fragment_hygiene" in by_vc["lin_add"]["manual_proof_warnings"][0]
    assert by_vc["bv_ops"]["winning_strategy"] == "cvc5_cpc_ethos"


def test_selector_stops_immediately_on_translation_failure(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    (wp_out / "vc_tr_Why3_CVC5.smt2").write_text(_SMT2_LIA, encoding="utf-8")

    attempts: list[str] = []

    def _fail_translation(*_a: Any, strategy: str = "default", **_kw: Any) -> dict[str, Any]:
        attempts.append(strategy)
        return {"ok": False, "stage": "translation", "error": "unsupported_construct"}

    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", _fail_translation)
    monkeypatch.setattr(
        wp_certify, "_certify_single_vc_tier2_smt", lambda *a, **kw: {"ok": True, "z3_fallback_only": False}
    )

    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        tier2_fallback_only=True,
        strict=True,
        strategy_policy="rules",
    )
    assert rc == 0
    assert report["vcs_tier2_smt"] == 1
    # Must NOT retry `default` after `rocq_lia` fails at translation stage
    assert attempts == ["rocq_lia"]


def test_try_external_rocq_proofs_rejects_forged_vc_name_and_theorem_name(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    smt_ind = wp_out / "typed" / "tri_even_Why3_CVC5.smt2"
    smt_ind.write_text(_SMT2_INDUCTIVE, encoding="utf-8", newline="\n")
    sha_ind = hashlib.sha256(_SMT2_INDUCTIVE.encode("utf-8")).hexdigest()

    proofs_dir = tmp_path / "proofs"
    proofs_dir.mkdir()
    # Candidate 1: forged vc_name with self-consistent forged theorem_name -> MUST reject before verifier!
    (proofs_dir / "01_forged_vc.json").write_text(
        json.dumps(
            {
                "vc_name": "forged_vc",
                "smt2_sha256": sha_ind,
                "theorem_name": "vc_forged_vc",
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
            }
        ),
        encoding="utf-8",
    )
    # Candidate 2: matching vc_name but forged theorem_name -> MUST reject before verifier!
    (proofs_dir / "02_forged_thm.json").write_text(
        json.dumps(
            {
                "vc_name": "tri_even",
                "smt2_sha256": sha_ind,
                "theorem_name": "vc_evil_thm",
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
            }
        ),
        encoding="utf-8",
    )
    # Candidate 3: empty string vc_name -> MUST reject before verifier!
    (proofs_dir / "03_empty_vc.json").write_text(
        json.dumps(
            {
                "vc_name": "",
                "smt2_sha256": sha_ind,
                "theorem_name": "vc_tri_even",
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
            }
        ),
        encoding="utf-8",
    )

    seen_calls: list[tuple[str, str | None]] = []

    def _mock_verify(
        smt2_text: str,
        vc_name: str,
        helper_block: str,
        proof_body: str,
        int_mem_vo: Path,
        float_math_vo: Path,
        *,
        timeout_sec: int = 30,
        expected_smt2_sha256: str | None = None,
        expected_theorem_name: str | None = None,
    ) -> ExternalRocqProofResult:
        seen_calls.append((vc_name, expected_theorem_name))
        return ExternalRocqProofResult(
            ok=True,
            vc_name=vc_name,
            theorem_name=expected_theorem_name or f"vc_{vc_name}",
            smt2_sha256=expected_smt2_sha256 or "",
            rocq_sha256="d" * 64,
            assumption_class="closed",
        )

    monkeypatch.setattr(wp_certify, "verify_external_rocq_proof", _mock_verify)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", lambda *a, **kw: {"ok": False, "stage": "coqc"})
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", lambda *a, **kw: {"ok": False})

    report_rej, rc_rej = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        tier2_fallback_only=True,
        strict=True,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
    )
    assert rc_rej == 1
    assert report_rej["vcs_tier1_rocq_manual"] == 0
    assert report_rej["vcs_uncertified"] == 1
    assert seen_calls == []
    warnings = report_rej["vcs"][0]["manual_proof_warnings"]
    assert any("stage=vc_name_mismatch" in w for w in warnings)
    assert any("stage=theorem_name_mismatch" in w for w in warnings)

    # Candidate 4: omitted vc_name and theorem_name -> verifier receives canonical vc_name and expected_theorem_name!
    (proofs_dir / "04_omitted_fields.json").write_text(
        json.dumps(
            {
                "smt2_sha256": sha_ind,
                "helper_block": _INDUCTIVE_HELPER_BLOCK,
                "proof_body": _INDUCTIVE_PROOF_BODY,
            }
        ),
        encoding="utf-8",
    )
    report_ok, rc_ok = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        tier2_fallback_only=True,
        strict=True,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
    )
    assert rc_ok == 0
    assert report_ok["vcs_tier1_rocq_manual"] == 1
    assert seen_calls == [("tri_even", "vc_tri_even")]


def test_run_full_certification_benchmark_goal_coverage_fail_closed(tmp_path: Path) -> None:
    wp_sum_four = {"total": 4, "proved": 2, "qed": 1, "terminating": 0, "unreachable": 0, "timeout": 2, "unknown": 0}
    # 1. Partial coverage (trivial 1 + rocq 1 + smt 0 = 2 < total 4) -> MUST fail closed
    assert (
        wp_certify._is_benchmark_certified(
            wp_rc=0,
            wp_sum=wp_sum_four,
            wp_all_proved=False,
            rocq_proofs_dir=tmp_path,
            b_rocq=1,
            b_rocq_manual=1,
            b_smt=0,
            b_uncert=0,
            emitted_smt_count=1,
        )
        is False
    )
    # 2. Fewer emitted SMT files than non-trivial goals (2 < 3) -> MUST fail closed
    assert (
        wp_certify._is_benchmark_certified(
            wp_rc=0,
            wp_sum=wp_sum_four,
            wp_all_proved=False,
            rocq_proofs_dir=tmp_path,
            b_rocq=2,
            b_rocq_manual=1,
            b_smt=1,
            b_uncert=0,
            emitted_smt_count=2,
        )
        is False
    )
    # 3. Non-zero frama-c return code -> MUST fail closed
    assert (
        wp_certify._is_benchmark_certified(
            wp_rc=1,
            wp_sum=wp_sum_four,
            wp_all_proved=False,
            rocq_proofs_dir=tmp_path,
            b_rocq=2,
            b_rocq_manual=1,
            b_smt=1,
            b_uncert=0,
            emitted_smt_count=3,
        )
        is False
    )
    # 4. Full coverage (trivial 1 + rocq 2 + smt 1 = 4 >= 4 and emitted 3 >= 3) -> certified
    assert (
        wp_certify._is_benchmark_certified(
            wp_rc=0,
            wp_sum=wp_sum_four,
            wp_all_proved=False,
            rocq_proofs_dir=tmp_path,
            b_rocq=2,
            b_rocq_manual=1,
            b_smt=1,
            b_uncert=0,
            emitted_smt_count=3,
        )
        is True
    )


# ---------------------------------------------------------------------------
# 3. Live Rocq 9.2 (coqc) End-to-End Integration Tests
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not HAS_COQC, reason="coqc not available on host")
def test_live_coqc_cli_export_verify_and_certify_wp_out(tmp_path: Path) -> None:
    tmp_libs = Path(tempfile.mkdtemp(prefix="wp_optc_libs_"))
    try:
        int_vo, flt_vo, _ = _resolve_wave1_rocq_libs(ROCQ_ROOT, tmp_libs)

        wp_out = tmp_path / "wp_out"
        (wp_out / "typed").mkdir(parents=True)
        smt_path = wp_out / "typed" / "tri_even_Why3_CVC5.smt2"
        smt_path.write_text(_SMT2_INDUCTIVE, encoding="utf-8", newline="\n")

        # 1. export-rocq-skeleton CLI
        skel_v = tmp_path / "tri_even_skel.v"
        skel_json = tmp_path / "tri_even_skel.json"
        p_skel = _run_smt_cert(
            "export-rocq-skeleton",
            "--smt2",
            str(smt_path),
            "--out-v",
            str(skel_v),
            "--out-json",
            str(skel_json),
        )
        assert p_skel.returncode == 0, p_skel.stderr
        meta = json.loads(skel_json.read_text(encoding="utf-8"))
        assert meta["ok"] is True

        # 2. Construct external proof JSON and verify via verify-rocq-proof CLI
        proofs_dir = tmp_path / "proofs"
        proofs_dir.mkdir()
        proof_json = proofs_dir / "tri_even_proof.json"
        proof_json.write_text(
            json.dumps(
                {
                    "vc_relpath": "typed/tri_even_Why3_CVC5.smt2",
                    "vc_name": meta["vc_name"],
                    "smt2_sha256": meta["smt2_sha256"],
                    "theorem_name": meta["theorem_name"],
                    "helper_block": _INDUCTIVE_HELPER_BLOCK,
                    "proof_body": _INDUCTIVE_PROOF_BODY,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        verdict_json = tmp_path / "verdict.json"
        p_ver = _run_smt_cert(
            "verify-rocq-proof",
            "--smt2",
            str(smt_path),
            "--proof-json",
            str(proof_json),
            "--rocq-root",
            str(ROCQ_ROOT),
            "--int-mem-vo",
            str(int_vo),
            "--float-math-vo",
            str(flt_vo),
            "--out-json",
            str(verdict_json),
        )
        assert p_ver.returncode == 0, p_ver.stderr
        verdict = json.loads(verdict_json.read_text(encoding="utf-8"))
        assert verdict["ok"] is True
        assert verdict["assumption_class"] == "closed"

        # 3. certify_wp_out_dir replays manual proof from scratch -> certified Tier-1 manual
        # Reuse precompiled libs by creating a thin rocq_root symlink/copy if needed
        report, rc = certify_wp_out_dir(
            wp_out_dir=wp_out,
            mlw_dir=CANONICAL_MLW_DIR,
            rocq_root=ROCQ_ROOT,
            manifest_path=DEFAULT_MANIFEST_PATH,
            out_json=tmp_path / "cert_out.json",
            tier2_fallback_only=True,
            strict=True,
            rocq_proofs_dir=proofs_dir,
            strategy_policy="rules",
            work_dir=tmp_libs / "cert_work",
        )
        assert rc == 0
        assert report["status"] == "certified"
        assert report["vcs_tier1_rocq"] == 1
        assert report["vcs_tier1_rocq_manual"] == 1
        assert report["vcs_uncertified"] == 0
        assert report["winning_strategy_counts"] == {"external_rocq_manual": 1}
        assert len(report["manual_rocq_proofs"]) == 1
        assert report["manual_rocq_proofs"][0]["assumption_class"] == "closed"
        assert export_rocq_skeleton(_SMT2_INDUCTIVE, "tri_even").smt2_sha256 == meta["smt2_sha256"]
    finally:
        shutil.rmtree(tmp_libs, ignore_errors=True)
