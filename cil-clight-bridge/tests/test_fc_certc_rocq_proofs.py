"""Unit and offline end-to-end tests for Option C1 + C2 in ``fc_certc``.

Covers:
1. CLI argument parsing for ``--rocq-proofs-dir`` and ``--strategy-policy``.
2. Exact fail-closed WP gate acceptance predicate (all 7 conditions) and
   ``evaluate_ub_and_spec_gate`` behavior both with and without ``--rocq-proofs-dir``.
3. ``_run_wp_vc_proofcheck`` manual Rocq proof zero-trust replay, tampered fallback,
   and strategy selector telemetry fields.
4. Real end-to-end offline ``fc-certc --wp`` inductive-lemma C99/ACSL canary test
   (runs inside ``framac-certify:latest`` when ``frama-c-verified``, ``ccomp``,
   and ``coqc`` are present; skipped cleanly on Windows host):
   - Fails closed WITHOUT ``--rocq-proofs-dir`` (zero binary emitted).
   - Succeeds WITH ``--rocq-proofs-dir`` supplying a kernel-checked Rocq proof JSON,
     emitting a verified ``x86_64-linux`` ELF and JSON certificate with
     ``vcs_tier1_rocq_manual >= 1``.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import pathlib
import shutil
import subprocess
import sys
from typing import Any

import pytest

BRIDGE_ROOT = pathlib.Path(__file__).resolve().parent.parent
FC_CERTC_DIR = BRIDGE_ROOT / "fc_certc"
WP_PROOFCHECK_ROOT = BRIDGE_ROOT.parent / "wp-why3-proofcheck"

HAS_LIVE_TOOLCHAIN = (
    shutil.which("frama-c-verified") is not None
    and shutil.which("ccomp") is not None
    and shutil.which("coqc") is not None
    and (FC_CERTC_DIR / "_bin" / "export_cil_sexp.cmxs").is_file()
    and (FC_CERTC_DIR / "_bin" / "cil_clight_validator.exe").is_file()
)


def _load_fc_certc() -> Any:
    spec = importlib.util.spec_from_file_location("fc_certc_optc_mod", FC_CERTC_DIR / "fc_certc.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------
# 1. CLI Parsing Tests
# ---------------------------------------------------------------------------


def test_cli_parses_rocq_proofs_dir_and_strategy_policy() -> None:
    fc_mod = _load_fc_certc()
    parser = fc_mod.build_arg_parser()

    ns_default = parser.parse_args(["prog.c", "-o", "prog.elf"])
    assert ns_default.rocq_proofs_dir is None
    assert ns_default.strategy_policy == "rules"

    for pol in ("off", "rules", "learned"):
        ns = parser.parse_args(
            ["prog.c", "-o", "prog.elf", "--wp", "--rocq-proofs-dir", "/tmp/proofs", "--strategy-policy", pol]
        )
        assert ns.rocq_proofs_dir == pathlib.Path("/tmp/proofs")
        assert ns.strategy_policy == pol

    with pytest.raises(SystemExit) as exc_info:
        parser.parse_args(["prog.c", "-o", "prog.elf", "--strategy-policy", "bogus"])
    assert exc_info.value.code == 2


# ---------------------------------------------------------------------------
# 2. Fail-Closed Acceptance Predicate Tests (all 7 conditions)
# ---------------------------------------------------------------------------


def test_evaluate_wp_proofcheck_acceptance_exact_seven_conditions() -> None:
    fc_mod = _load_fc_certc()

    base_ok = {
        "vcs_tier1_rocq": 2,
        "vcs_tier2_smt": 1,
        "uncertified_vcs": 0,
        "ethos_rejected": 0,
        "trust_step_count": 0,
        "admitted_count": 0,
        "unexpected_axioms_count": 0,
    }
    ok, errs = fc_mod.evaluate_wp_proofcheck_acceptance(
        base_ok,
        total_goals=5,
        trivial_qed=2,
        non_trivial_expected=3,
        emitted_vcs_count=3,
        disallowed_diags=(),
    )
    assert ok is True
    assert errs == []

    # Condition 1: trivial_qed + vcs_tier1_rocq + vcs_tier2_smt < total_goals
    ok1, errs1 = fc_mod.evaluate_wp_proofcheck_acceptance(
        {**base_ok, "vcs_tier1_rocq": 1},
        total_goals=5,
        trivial_qed=2,
        non_trivial_expected=3,
        emitted_vcs_count=3,
    )
    assert ok1 is False and any("wp_goals_not_covered" in e for e in errs1)

    # Condition 2: emitted_vcs_count < non_trivial_expected
    ok2, errs2 = fc_mod.evaluate_wp_proofcheck_acceptance(
        base_ok,
        total_goals=5,
        trivial_qed=2,
        non_trivial_expected=3,
        emitted_vcs_count=2,
    )
    assert ok2 is False and any("wp_missing_emitted_vcs" in e for e in errs2)

    # Conditions 3..7: uncertified, ethos_rejected, trust_step_count, admitted_count, unexpected_axioms_count
    for field_name in (
        "uncertified_vcs",
        "ethos_rejected",
        "trust_step_count",
        "admitted_count",
        "unexpected_axioms_count",
    ):
        ok_bad, errs_bad = fc_mod.evaluate_wp_proofcheck_acceptance(
            {**base_ok, field_name: 1},
            total_goals=5,
            trivial_qed=2,
            non_trivial_expected=3,
            emitted_vcs_count=3,
        )
        assert ok_bad is False
        assert any(field_name in e for e in errs_bad)

    # Disallowed WP unsound diagnostics also fail closed
    ok_diag, errs_diag = fc_mod.evaluate_wp_proofcheck_acceptance(
        base_ok,
        total_goals=5,
        trivial_qed=2,
        non_trivial_expected=3,
        emitted_vcs_count=3,
        disallowed_diags=["[wp] Warning: Memory model hypotheses for function 'foo'"],
    )
    assert ok_diag is False and any("wp_unsound_diagnostics" in e for e in errs_diag)


def test_ub_gate_with_and_without_rocq_proofs_dir() -> None:
    fc_mod = _load_fc_certc()
    props_with_unknown_acsl = [
        {
            "kind": "alarm",
            "status": "valid",
            "function": "tri_double",
            "file": "/tmp/p.c:10",
            "line": 10,
            "user_loc": True,
        },
        {
            "kind": "acsl_ensures",
            "status": "unknown",
            "function": "tri_double",
            "file": "/tmp/p.c:9",
            "line": 9,
            "user_loc": True,
            "description": "ensures\n0 <= \\result",
        },
        {
            "kind": "other",
            "status": "unknown",
            "function": "<global>",
            "file": "/tmp/p.c:2-3",
            "line": 2,
            "user_loc": True,
            "description": "lemma\ntri_product_even",
        },
    ]
    matching_discharged = [
        {
            "property": "tri_double_ensures",
            "function": "tri_double",
            "file": "/tmp/p.c",
            "line": 9,
            "kind": "acsl_ensures",
            "subkind": "ensures",
            "goals": ["typed_tri_double_ensures"],
            "discharged_by": ["tier1_rocq"],
        },
        {
            "property": "lemma_tri_product_even",
            "function": "<global>",
            "file": "/tmp/p.c",
            "line": 2,
            "kind": "other",
            "subkind": "lemma",
            "lemma_name": "tri_product_even",
            "goals": ["typed_lemma_tri_product_even"],
            "discharged_by": ["tier1_rocq_manual"],
        },
    ]
    base_manual_wp = {
        "ok": True,
        "mlw_preflight_passed": True,
        "wp_goals_total": 2,
        "wp_trivial_qed_goals": 0,
        "vcs_tier1_rocq": 2,
        "vcs_tier1_rocq_manual": 1,
        "vcs_tier2_smt": 0,
        "uncertified_vcs": 0,
        "ethos_rejected": 0,
        "trust_step_count": 0,
        "admitted_count": 0,
        "unexpected_axioms_count": 0,
        "rocq_proofs_dir": "/tmp/proofs",
        "wp_discharged_properties": matching_discharged,
    }

    # Without rocq_proofs_dir: unknown ACSL property MUST fail closed!
    ok_no_dir, _ = fc_mod.evaluate_ub_and_spec_gate(
        props_with_unknown_acsl,
        wp_enabled=True,
        wp_proofcheck_result={
            **base_manual_wp,
            "vcs_tier1_rocq_manual": 0,
            "rocq_proofs_dir": None,
        },
    )
    assert ok_no_dir is False

    # With rocq_proofs_dir but MISSING wp_discharged_properties mapping: MUST fail closed!
    ok_no_map, _ = fc_mod.evaluate_ub_and_spec_gate(
        props_with_unknown_acsl,
        wp_enabled=True,
        wp_proofcheck_result={**base_manual_wp, "wp_discharged_properties": []},
    )
    assert ok_no_map is False

    # With rocq_proofs_dir & strictly matched wp_discharged_properties: unknown ACSL passes
    ok_with_manual, summary_manual = fc_mod.evaluate_ub_and_spec_gate(
        props_with_unknown_acsl,
        wp_enabled=True,
        wp_proofcheck_result=base_manual_wp,
    )
    assert ok_with_manual is True
    assert summary_manual["gate_passed"] is True

    # Unproved RTE alarm MUST STILL fail closed even with --rocq-proofs-dir!
    props_bad_alarm = [
        {
            "kind": "alarm",
            "status": "unknown",
            "function": "tri_double",
            "file": "/tmp/p.c:10",
            "line": 10,
            "user_loc": True,
        },
        props_with_unknown_acsl[1],
    ]
    ok_alarm, _ = fc_mod.evaluate_ub_and_spec_gate(
        props_bad_alarm,
        wp_enabled=True,
        wp_proofcheck_result=base_manual_wp,
    )
    assert ok_alarm is False

    # Invalid ACSL property MUST STILL fail closed even with --rocq-proofs-dir!
    props_invalid_acsl = [
        props_with_unknown_acsl[0],
        {**props_with_unknown_acsl[1], "status": "invalid"},
    ]
    ok_inv, _ = fc_mod.evaluate_ub_and_spec_gate(
        props_invalid_acsl,
        wp_enabled=True,
        wp_proofcheck_result=base_manual_wp,
    )
    assert ok_inv is False


def test_ub_gate_never_waives_acsl_requires_or_unrelated_unknown_properties() -> None:
    fc_mod = _load_fc_certc()
    lemma_prop = {
        "kind": "other",
        "status": "unknown",
        "function": "<global>",
        "file": "/tmp/canary.c:2-3",
        "line": 2,
        "user_loc": True,
        "description": "lemma\ntri_product_even",
    }
    discharged_lemma = {
        "property": "lemma_tri_product_even",
        "function": "<global>",
        "file": "/tmp/canary.c",
        "line": 2,
        "kind": "other",
        "subkind": "lemma",
        "lemma_name": "tri_product_even",
        "goals": ["typed_lemma_tri_product_even"],
        "discharged_by": ["tier1_rocq_manual"],
    }
    wp_res = {
        "ok": True,
        "mlw_preflight_passed": True,
        "wp_goals_total": 2,
        "wp_trivial_qed_goals": 1,
        "vcs_tier1_rocq": 1,
        "vcs_tier1_rocq_manual": 1,
        "vcs_tier2_smt": 0,
        "uncertified_vcs": 0,
        "ethos_rejected": 0,
        "trust_step_count": 0,
        "admitted_count": 0,
        "unexpected_axioms_count": 0,
        "rocq_proofs_dir": "/tmp/proofs",
        "wp_discharged_properties": [
            discharged_lemma,
            {
                "property": "tri_double_assigns",
                "function": "tri_double",
                "file": "/tmp/canary.c",
                "line": 17,
                "kind": "acsl_assigns",
                "subkind": "assigns",
                "goals": ["typed_tri_double_assigns"],
                "discharged_by": ["qed"],
            },
            # Even if a bogus entry tried to claim main_requires was discharged, acsl_requires MUST NEVER be waived!
            {
                "property": "main_requires",
                "function": "main",
                "file": "/tmp/canary.c",
                "line": 20,
                "kind": "acsl_requires",
                "subkind": "requires",
                "goals": ["typed_main_requires"],
                "discharged_by": ["tier1_rocq_manual"],
            },
        ],
    }

    # 1. Unproved entry-point `acsl_requires` on `main` (unknown or valid_under_hyp) MUST fail closed
    for bad_status in ("unknown", "valid_under_hyp"):
        ok_req, summary_req = fc_mod.evaluate_ub_and_spec_gate(
            [
                lemma_prop,
                {
                    "kind": "acsl_requires",
                    "status": bad_status,
                    "function": "main",
                    "file": "/tmp/canary.c:20",
                    "line": 20,
                    "user_loc": True,
                    "description": "requires\nx > 0",
                },
            ],
            wp_enabled=True,
            wp_proofcheck_result=wp_res,
        )
        assert ok_req is False
        assert summary_req["acsl_unproved"] == 1

    # 2. Unrelated unknown ACSL properties (non-WP, wrong line, different lemma, or same-line different kind) MUST fail closed
    unrelated_cases = [
        {
            "kind": "acsl_ensures",
            "status": "unknown",
            "function": "tri_double",
            "file": "/tmp/canary.c:9",
            "line": 9,
            "user_loc": True,
            "description": "ensures\n\\result == 999",
        },
        {
            "kind": "acsl_allocates",
            "status": "unknown",
            "function": "tri_double",
            "file": "/tmp/canary.c:11",
            "line": 11,
            "user_loc": True,
            "description": "allocates \\nothing;",
        },
        {
            "kind": "other",
            "status": "unknown",
            "function": "<global>",
            "file": "/tmp/canary.c:2-3",
            "line": 2,
            "user_loc": True,
            "description": "lemma\ndifferent_unproved_lemma",
        },
        {
            # Same file/function/line=17 as discharged tri_double_assigns, but DIFFERENT kind (acsl_behavior)
            "kind": "acsl_behavior",
            "status": "unknown",
            "function": "tri_double",
            "file": "/tmp/canary.c:17-20",
            "line": 17,
            "user_loc": True,
            "description": "complete\n small",
        },
    ]
    for bad_prop in unrelated_cases:
        ok_unrel, _ = fc_mod.evaluate_ub_and_spec_gate(
            [lemma_prop, bad_prop],
            wp_enabled=True,
            wp_proofcheck_result=wp_res,
        )
        assert ok_unrel is False, f"Expected fail-closed for unrelated property {bad_prop}"


def test_parse_wp_report_discharged_properties_strict_coverage() -> None:
    fc_mod = _load_fc_certc()
    wp_report = [
        {
            "goal": "typed_lemma_tri_product_even",
            "property": "lemma_tri_product_even",
            "file": "/tmp/p.c",
            "line": 2,
            "smoke": False,
            "passed": False,
            "verdict": "timeout",
            "provers": [{"prover": "qed", "success": 0}, {"prover": "Alt-Ergo:2.6.4", "success": 0}],
        },
        {
            "goal": "typed_loop_fn_loop_invariant_established",
            "property": "loop_fn_loop_invariant",
            "file": "/tmp/p.c",
            "line": 23,
            "function": "loop_fn",
            "smoke": False,
            "passed": True,
            "verdict": "valid",
            "provers": [{"prover": "qed", "success": 1}],
        },
        {
            "goal": "typed_loop_fn_loop_invariant_preserved",
            "property": "loop_fn_loop_invariant",
            "file": "/tmp/p.c",
            "line": 23,
            "function": "loop_fn",
            "smoke": False,
            "passed": True,
            "verdict": "valid",
            "provers": [{"prover": "qed", "success": 0}, {"prover": "Alt-Ergo:2.6.4", "success": 1}],
        },
        {
            "goal": "typed_main_requires",
            "property": "main_requires",
            "file": "/tmp/p.c",
            "line": 30,
            "function": "main",
            "smoke": False,
            "passed": False,
            "verdict": "timeout",
            "provers": [{"prover": "qed", "success": 0}],
        },
        {
            "goal": "typed_tri_double_assigns",
            "property": "tri_double_assigns",
            "file": "/tmp/p.c",
            "line": 11,
            "function": "tri_double",
            "smoke": False,
            "passed": True,
            "verdict": "valid",
            "provers": [{"prover": "qed", "success": 1}],
        },
    ]

    # When loop_invariant_preserved VC is NOT certified, loop_fn_loop_invariant MUST NOT be discharged!
    vcs_partial = [
        {
            "vc_name": "lemma_tri_product_even",
            "smt2_relpath": "typed/lemma_tri_product_even_Why3_CVC5.smt2",
            "ok": True,
            "tier": "tier1_rocq",
            "proof_origin": "external_rocq_verified",
        },
        {
            "vc_name": "loop_fn_loop_invariant_preserved",
            "smt2_relpath": "typed/loop_fn_loop_invariant_preserved_Why3_CVC5.smt2",
            "ok": False,
            "tier": "uncertified",
            "proof_origin": "",
        },
    ]
    discharged_partial = fc_mod.parse_wp_report_discharged_properties(wp_report, vcs_partial)
    prop_ids_partial = {p["property"] for p in discharged_partial}
    assert "lemma_tri_product_even" in prop_ids_partial
    assert "tri_double_assigns" in prop_ids_partial
    assert "loop_fn_loop_invariant" not in prop_ids_partial
    assert "main_requires" not in prop_ids_partial

    # When loop_invariant_preserved IS certified, both goals of loop_fn_loop_invariant are covered!
    vcs_full = [vcs_partial[0], {**vcs_partial[1], "ok": True, "tier": "tier2_ethos"}]
    discharged_full = fc_mod.parse_wp_report_discharged_properties(wp_report, vcs_full)
    prop_ids_full = {p["property"] for p in discharged_full}
    assert "loop_fn_loop_invariant" in prop_ids_full
    assert "main_requires" not in prop_ids_full


def test_run_wp_vc_proofcheck_uses_canonical_vc_name_and_rejects_forged_bindings(
    tmp_path: pathlib.Path,
) -> None:
    fc_mod = _load_fc_certc()
    sys.path.insert(0, str(WP_PROOFCHECK_ROOT))
    from smt_cert import wp_certify
    from smt_cert.vc_to_rocq import ExternalRocqProofResult

    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    smt_text = '(set-logic ALL)\n;; Goal "wp"\n(assert (not (forall ((n Int)) (=> (<= 0 n) (<= 0 n)))))\n(check-sat)\n'
    smt_path = wp_out / "typed" / "lemma_tri_product_even_Why3_CVC5_1_1_2.smt2"
    smt_path.write_text(smt_text, encoding="utf-8", newline="\n")
    smt_sha = hashlib.sha256(smt_text.encode("utf-8")).hexdigest()

    proofs_dir = tmp_path / "proofs"
    proofs_dir.mkdir()
    # Forged vc_name with matching forged theorem_name MUST be rejected!
    (proofs_dir / "01_forged.json").write_text(
        json.dumps(
            {
                "vc_name": "forged_lemma",
                "smt2_sha256": smt_sha,
                "theorem_name": "vc_forged_lemma",
                "helper_block": "",
                "proof_body": "intros. lia.",
            }
        ),
        encoding="utf-8",
    )

    verify_seen: list[tuple[str, str | None]] = []

    def _mock_verify(
        text: str,
        vc_name: str,
        helper_block: str,
        proof_body: str,
        int_mem_vo: pathlib.Path,
        float_math_vo: pathlib.Path,
        *,
        timeout_sec: int = 30,
        expected_smt2_sha256: str | None = None,
        expected_theorem_name: str | None = None,
    ) -> ExternalRocqProofResult:
        verify_seen.append((vc_name, expected_theorem_name))
        return ExternalRocqProofResult(
            ok=True,
            vc_name=vc_name,
            theorem_name=expected_theorem_name or f"vc_{vc_name}",
            smt2_sha256=expected_smt2_sha256 or "",
            rocq_sha256="a" * 64,
            assumption_class="closed",
        )

    api = {
        "certify_tier1_rocq": lambda *_a, **_kw: {"ok": False, "stage": "coqc"},
        "certify_tier2_smt": lambda *_a, require_ethos=True, allow_incomplete=False, allow_z3_fallback=False: {
            "ok": False,
            "cvc5_alf": {
                "ok": False,
                "ethos_checked": True,
                "ethos_passed": False,
                "ethos_rejected": True,
                "trust_steps": 0,
            },
        },
        "load_external_rocq_proof_index": wp_certify.load_external_rocq_proof_index,
        "try_external_rocq_proofs": wp_certify._try_external_rocq_proofs,
        "canonical_vc_name": wp_certify._canonical_vc_name,
        "verify_external_rocq_proof": _mock_verify,
    }

    agg_forged = fc_mod._run_wp_vc_proofcheck(
        smt_files=[smt_path],
        wp_out_dir=wp_out,
        vc_work_dir=tmp_path,
        int_mem_vo=tmp_path,
        float_math_vo=tmp_path,
        wp_timeout=5,
        api=api,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
    )
    assert agg_forged["vcs_tier1_rocq_manual"] == 0
    assert agg_forged["uncertified_vcs"] == 1
    assert agg_forged["vcs"][0]["vc_name"] == "lemma_tri_product_even"
    assert agg_forged["vcs"][0]["smt2_relpath"] == "typed/lemma_tri_product_even_Why3_CVC5_1_1_2.smt2"
    assert verify_seen == []

    # Add valid canonical proof -> MUST pass with canonical vc_name and expected_theorem_name
    (proofs_dir / "02_valid.json").write_text(
        json.dumps(
            {
                "vc_name": "lemma_tri_product_even",
                "smt2_sha256": smt_sha,
                "theorem_name": "vc_lemma_tri_product_even",
                "helper_block": "",
                "proof_body": "intros. lia.",
            }
        ),
        encoding="utf-8",
    )
    agg_ok = fc_mod._run_wp_vc_proofcheck(
        smt_files=[smt_path],
        wp_out_dir=wp_out,
        vc_work_dir=tmp_path,
        int_mem_vo=tmp_path,
        float_math_vo=tmp_path,
        wp_timeout=5,
        api=api,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
    )
    assert agg_ok["vcs_tier1_rocq_manual"] == 1
    assert agg_ok["uncertified_vcs"] == 0
    assert verify_seen == [("lemma_tri_product_even", "vc_lemma_tri_product_even")]


def test_run_framac_ub_gate_without_proofs_dir_rejects_unproved_wp_goals(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """When --rocq-proofs-dir is None, unproved WP goals reject BEFORE VC proofchecking."""
    fc_mod = _load_fc_certc()
    cil_json = tmp_path / "cil.json"

    class _FakePreflight:
        ok = True
        errors: tuple[str, ...] = ()

        def to_dict(self) -> dict[str, Any]:
            return {"ok": True}

    def _fake_run_cmd(cmd: list[str], **_kw: Any) -> subprocess.CompletedProcess[str]:
        if "-wp-out" in cmd:
            wp_out = pathlib.Path(cmd[cmd.index("-wp-out") + 1])
            (wp_out / "typed").mkdir(parents=True, exist_ok=True)
            (wp_out / "typed" / "tri_Why3_CVC5.smt2").write_text(
                '(set-logic ALL)\n;; Goal "wp"\n(assert (not (forall ((x Int)) (= x x))))\n(check-sat)\n',
                encoding="utf-8",
            )
            return subprocess.CompletedProcess(cmd, 0, stdout="[wp] Proved goals:    0 / 1\n  Timeout: 1\n", stderr="")
        cil_json.write_text(
            json.dumps({"properties": [{"kind": "acsl_ensures", "status": "unknown", "user_loc": True}]}),
            encoding="utf-8",
        )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    vc_check_called = False

    def _must_not_run_vc_check(**_kw: Any) -> dict[str, Any]:
        nonlocal vc_check_called
        vc_check_called = True
        return {}

    monkeypatch.setattr(fc_mod, "run_cmd", _fake_run_cmd)
    monkeypatch.setattr(fc_mod, "_run_wp_vc_proofcheck", _must_not_run_vc_check)
    monkeypatch.setattr(
        fc_mod,
        "_import_wp_proofcheck_api",
        lambda _root: {
            "run_preflight_mlw_gate": lambda *_a, **_kw: _FakePreflight(),
            "prepare_patched_wp_share": lambda _mlw, wd, framac_bin="": wd / "wp_share",
            "precompile_wave1_rocq_libs": lambda *_a: (tmp_path, tmp_path, 0.0),
            "certify_tier1_rocq": lambda *_a, **_kw: {"ok": False},
            "certify_tier2_smt": lambda *_a, **_kw: {"ok": False},
            "parse_wp_summary": lambda _txt: {"proved": 0, "total": 1, "qed": 0, "terminating": 0, "unreachable": 0},
            "scan_wp_unsound_diagnostics": lambda _txt: [],
        },
    )

    args = argparse.Namespace(
        framac_extra=[],
        slevel=64,
        eva_domains=None,
        use_heuristics=False,
        main_fn=None,
        wp=True,
        wp_proofcheck_root=WP_PROOFCHECK_ROOT,
        wp_mlw_dir=None,
        wp_timeout=5,
        rocq_proofs_dir=None,
        strategy_policy="rules",
        timeout=60,
        cert=tmp_path / "cert.json",
        html=None,
    )
    cert: dict[str, Any] = {
        "status": "rejected",
        "failed_gate": None,
        "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
    }
    res, rc = fc_mod.run_framac_ub_gate(
        framac_bin="frama-c-verified",
        machdep="gcc_x86_64",
        input_paths=[tmp_path / "dummy.c"],
        exporter_cmxs=tmp_path / "export.cmxs",
        cil_json_path=cil_json,
        args=args,
        cwd=tmp_path,
        cert=cert,
        label="test",
    )
    assert res is None
    assert rc == 11
    assert vc_check_called is False
    assert any("wp_goals_unproved" in e for e in cert["framac_verification"]["wp_proofcheck"]["errors"])


def test_run_framac_ub_gate_with_proofs_dir_proceeds_and_certifies(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """When --rocq-proofs-dir is supplied, unproved WP goals proceed to manual Rocq replay."""
    fc_mod = _load_fc_certc()
    cil_json = tmp_path / "cil.json"
    proofs_dir = tmp_path / "proofs"
    proofs_dir.mkdir()

    class _FakePreflight:
        ok = True
        errors: tuple[str, ...] = ()

        def to_dict(self) -> dict[str, Any]:
            return {"ok": True}

    dummy_c = tmp_path / "dummy.c"
    pass2_saw_wp_report_flag = False

    def _fake_run_cmd(cmd: list[str], **_kw: Any) -> subprocess.CompletedProcess[str]:
        nonlocal pass2_saw_wp_report_flag
        if "-wp-out" in cmd:
            wp_out = pathlib.Path(cmd[cmd.index("-wp-out") + 1])
            (wp_out / "typed").mkdir(parents=True, exist_ok=True)
            (wp_out / "typed" / "lemma_tri_product_even_Why3_CVC5.smt2").write_text(
                '(set-logic ALL)\n;; Goal "wp"\n(assert (not (forall ((n Int)) (=> (<= 0 n) (exists ((q Int)) (= (* n (+ n 1)) (* 2 q)))))))\n(check-sat)\n',
                encoding="utf-8",
            )
            if "-wp-report-json" in cmd:
                pass2_saw_wp_report_flag = True
                rep_path = pathlib.Path(cmd[cmd.index("-wp-report-json") + 1])
                rep_path.write_text(
                    json.dumps(
                        [
                            {
                                "goal": "typed_lemma_tri_product_even",
                                "property": "lemma_tri_product_even",
                                "file": str(dummy_c),
                                "line": 2,
                                "smoke": False,
                                "passed": False,
                                "verdict": "timeout",
                                "provers": [
                                    {"prover": "qed", "success": 0},
                                    {"prover": "Alt-Ergo:2.6.4", "success": 0},
                                ],
                            }
                        ]
                    ),
                    encoding="utf-8",
                )
            return subprocess.CompletedProcess(cmd, 0, stdout="[wp] Proved goals:    0 / 1\n  Timeout: 1\n", stderr="")
        cil_json.write_text(
            json.dumps(
                {
                    "properties": [
                        {
                            "kind": "alarm",
                            "status": "valid",
                            "function": "main",
                            "file": f"{dummy_c}:10",
                            "line": 10,
                            "user_loc": True,
                        },
                        {
                            "kind": "other",
                            "status": "unknown",
                            "function": "<global>",
                            "file": f"{dummy_c}:2-3",
                            "line": 2,
                            "user_loc": True,
                            "description": "lemma\ntri_product_even",
                        },
                    ]
                }
            ),
            encoding="utf-8",
        )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(fc_mod, "run_cmd", _fake_run_cmd)
    monkeypatch.setattr(fc_mod, "_resolve_wave1_vo_dirs", lambda *_a: (tmp_path, tmp_path))
    monkeypatch.setattr(
        fc_mod,
        "_run_wp_vc_proofcheck",
        lambda **_kw: {
            "tier1_rocq_certified": 1,
            "vcs_tier1_rocq": 1,
            "vcs_tier1_rocq_manual": 1,
            "tier2_ethos_certified": 0,
            "vcs_tier2_smt": 0,
            "uncertified_vcs": 0,
            "ethos_checked": 0,
            "ethos_passed": 0,
            "ethos_rejected": 0,
            "trust_step_count": 0,
            "admitted_count": 0,
            "unexpected_axioms_count": 0,
            "strategy_policy": "rules",
            "selector_overhead_ms_total": 0.25,
            "tier1_skipped_unsupported": 0,
            "winning_strategy_counts": {"external_rocq_manual": 1},
            "manual_rocq_proofs": [{"vc_name": "lemma_tri_product_even", "assumption_class": "closed"}],
            "vcs": [
                {
                    "vc_name": "lemma_tri_product_even",
                    "smt2_relpath": "typed/lemma_tri_product_even_Why3_CVC5.smt2",
                    "ok": True,
                    "tier": "tier1_rocq",
                    "proof_origin": "external_rocq_verified",
                }
            ],
        },
    )
    monkeypatch.setattr(
        fc_mod,
        "_import_wp_proofcheck_api",
        lambda _root: {
            "run_preflight_mlw_gate": lambda *_a, **_kw: _FakePreflight(),
            "prepare_patched_wp_share": lambda _mlw, wd, framac_bin="": wd / "wp_share",
            "precompile_wave1_rocq_libs": lambda *_a: (tmp_path, tmp_path, 0.0),
            "certify_tier1_rocq": lambda *_a, **_kw: {"ok": False},
            "certify_tier2_smt": lambda *_a, **_kw: {"ok": False},
            "parse_wp_summary": lambda _txt: {"proved": 0, "total": 1, "qed": 0, "terminating": 0, "unreachable": 0},
            "scan_wp_unsound_diagnostics": lambda _txt: [],
        },
    )

    args = argparse.Namespace(
        framac_extra=[],
        slevel=64,
        eva_domains=None,
        use_heuristics=False,
        main_fn=None,
        wp=True,
        wp_proofcheck_root=WP_PROOFCHECK_ROOT,
        wp_mlw_dir=None,
        wp_timeout=5,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
        timeout=60,
        cert=tmp_path / "cert.json",
        html=None,
    )
    cert: dict[str, Any] = {
        "status": "rejected",
        "failed_gate": None,
        "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
    }
    ub_summary, rc = fc_mod.run_framac_ub_gate(
        framac_bin="frama-c-verified",
        machdep="gcc_x86_64",
        input_paths=[dummy_c],
        exporter_cmxs=tmp_path / "export.cmxs",
        cil_json_path=cil_json,
        args=args,
        cwd=tmp_path,
        cert=cert,
        label="test",
    )
    assert pass2_saw_wp_report_flag is True
    assert rc == 0
    assert ub_summary is not None and ub_summary["gate_passed"] is True
    wp_pc = cert["framac_verification"]["wp_proofcheck"]
    assert wp_pc["ok"] is True
    assert wp_pc["vcs_tier1_rocq_manual"] == 1
    assert wp_pc["winning_strategy_counts"] == {"external_rocq_manual": 1}
    assert len(wp_pc["wp_discharged_properties"]) == 1
    assert wp_pc["wp_discharged_properties"][0]["property"] == "lemma_tri_product_even"


def test_run_framac_ub_gate_with_proofs_dir_rejects_unproved_main_requires(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Even when --rocq-proofs-dir discharges an inductive lemma, unproved main requires MUST fail closed."""
    fc_mod = _load_fc_certc()
    cil_json = tmp_path / "cil.json"
    proofs_dir = tmp_path / "proofs"
    proofs_dir.mkdir()
    dummy_c = tmp_path / "dummy.c"

    class _FakePreflight:
        ok = True
        errors: tuple[str, ...] = ()

        def to_dict(self) -> dict[str, Any]:
            return {"ok": True}

    def _fake_run_cmd(cmd: list[str], **_kw: Any) -> subprocess.CompletedProcess[str]:
        if "-wp-out" in cmd:
            wp_out = pathlib.Path(cmd[cmd.index("-wp-out") + 1])
            (wp_out / "typed").mkdir(parents=True, exist_ok=True)
            (wp_out / "typed" / "lemma_tri_product_even_Why3_CVC5.smt2").write_text(
                '(set-logic ALL)\n;; Goal "wp"\n(assert (not (forall ((n Int)) (=> (<= 0 n) (<= 0 n)))))\n(check-sat)\n',
                encoding="utf-8",
            )
            rep_path = pathlib.Path(cmd[cmd.index("-wp-report-json") + 1])
            rep_path.write_text(
                json.dumps(
                    [
                        {
                            "goal": "typed_lemma_tri_product_even",
                            "property": "lemma_tri_product_even",
                            "file": str(dummy_c),
                            "line": 2,
                            "smoke": False,
                            "passed": False,
                            "verdict": "timeout",
                            "provers": [{"prover": "qed", "success": 0}],
                        }
                    ]
                ),
                encoding="utf-8",
            )
            return subprocess.CompletedProcess(cmd, 0, stdout="[wp] Proved goals:    0 / 1\n  Timeout: 1\n", stderr="")
        cil_json.write_text(
            json.dumps(
                {
                    "properties": [
                        {
                            "kind": "other",
                            "status": "unknown",
                            "function": "<global>",
                            "file": f"{dummy_c}:2-3",
                            "line": 2,
                            "user_loc": True,
                            "description": "lemma\ntri_product_even",
                        },
                        {
                            "kind": "acsl_requires",
                            "status": "unknown",
                            "function": "main",
                            "file": f"{dummy_c}:15",
                            "line": 15,
                            "user_loc": True,
                            "description": "requires\nx > 0",
                        },
                    ]
                }
            ),
            encoding="utf-8",
        )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(fc_mod, "run_cmd", _fake_run_cmd)
    monkeypatch.setattr(fc_mod, "_resolve_wave1_vo_dirs", lambda *_a: (tmp_path, tmp_path))
    monkeypatch.setattr(
        fc_mod,
        "_run_wp_vc_proofcheck",
        lambda **_kw: {
            "tier1_rocq_certified": 1,
            "vcs_tier1_rocq": 1,
            "vcs_tier1_rocq_manual": 1,
            "tier2_ethos_certified": 0,
            "vcs_tier2_smt": 0,
            "uncertified_vcs": 0,
            "ethos_checked": 0,
            "ethos_passed": 0,
            "ethos_rejected": 0,
            "trust_step_count": 0,
            "admitted_count": 0,
            "unexpected_axioms_count": 0,
            "strategy_policy": "rules",
            "selector_overhead_ms_total": 0.25,
            "tier1_skipped_unsupported": 0,
            "winning_strategy_counts": {"external_rocq_manual": 1},
            "manual_rocq_proofs": [{"vc_name": "lemma_tri_product_even", "assumption_class": "closed"}],
            "vcs": [
                {
                    "vc_name": "lemma_tri_product_even",
                    "smt2_relpath": "typed/lemma_tri_product_even_Why3_CVC5.smt2",
                    "ok": True,
                    "tier": "tier1_rocq",
                    "proof_origin": "external_rocq_verified",
                }
            ],
        },
    )
    monkeypatch.setattr(
        fc_mod,
        "_import_wp_proofcheck_api",
        lambda _root: {
            "run_preflight_mlw_gate": lambda *_a, **_kw: _FakePreflight(),
            "prepare_patched_wp_share": lambda _mlw, wd, framac_bin="": wd / "wp_share",
            "precompile_wave1_rocq_libs": lambda *_a: (tmp_path, tmp_path, 0.0),
            "certify_tier1_rocq": lambda *_a, **_kw: {"ok": False},
            "certify_tier2_smt": lambda *_a, **_kw: {"ok": False},
            "parse_wp_summary": lambda _txt: {"proved": 0, "total": 1, "qed": 0, "terminating": 0, "unreachable": 0},
            "scan_wp_unsound_diagnostics": lambda _txt: [],
        },
    )

    args = argparse.Namespace(
        framac_extra=[],
        slevel=64,
        eva_domains=None,
        use_heuristics=False,
        main_fn=None,
        wp=True,
        wp_proofcheck_root=WP_PROOFCHECK_ROOT,
        wp_mlw_dir=None,
        wp_timeout=5,
        rocq_proofs_dir=proofs_dir,
        strategy_policy="rules",
        timeout=60,
        cert=tmp_path / "cert.json",
        html=None,
    )
    cert: dict[str, Any] = {
        "status": "rejected",
        "failed_gate": None,
        "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
    }
    res, rc = fc_mod.run_framac_ub_gate(
        framac_bin="frama-c-verified",
        machdep="gcc_x86_64",
        input_paths=[dummy_c],
        exporter_cmxs=tmp_path / "export.cmxs",
        cil_json_path=cil_json,
        args=args,
        cwd=tmp_path,
        cert=cert,
        label="test",
    )
    assert res is None
    assert rc == 11
    assert cert["failed_gate"] == "ub_and_spec_gate"
    assert cert["framac_verification"]["ub_and_spec_gate"]["acsl_unproved"] == 1


# ---------------------------------------------------------------------------
# 3. Real Offline End-to-End Inductive-Lemma Canary (inside framac-certify)
# ---------------------------------------------------------------------------

_INDUCTIVE_CANARY_C = """\
/*@
  lemma tri_product_even:
    \\forall integer n; 0 <= n ==> \\exists integer q; n * (n + 1) == 2 * q;
*/

/*@
  requires 0 <= n && n <= 1000;
  assigns \\nothing;
  ensures 0 <= \\result;
*/
int tri_double(int n) {
    return n * (n + 1);
}

int main(void) {
    int r = tri_double(10);
    return (r == 110) ? 0 : 1;
}
"""

_CANARY_HELPER_BLOCK = """\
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

_CANARY_PROOF_BODY = """\
intros n Hn.
exists (wp_tri_nat (Z.to_nat n)).
pose proof (wp_tri_nat_double (Z.to_nat n)) as Htri.
rewrite Z2Nat.id in Htri by lia.
nia.
"""


@pytest.mark.skipif(not HAS_LIVE_TOOLCHAIN, reason="Live frama-c-verified/ccomp/coqc toolchain unavailable on host")
def test_e2e_fc_certc_inductive_lemma_fails_without_and_passes_with_rocq_proofs_dir(
    tmp_path: pathlib.Path,
) -> None:
    c_file = tmp_path / "inductive_canary.c"
    c_file.write_text(_INDUCTIVE_CANARY_C, encoding="utf-8", newline="\n")

    fc_script = FC_CERTC_DIR / "fc_certc.py"
    elf_no_proof = tmp_path / "canary_no_proof.elf"
    cert_no_proof = tmp_path / "cert_no_proof.json"

    # 1. Without --rocq-proofs-dir: MUST fail closed and emit NO binary!
    res_fail = subprocess.run(
        [
            sys.executable,
            str(fc_script),
            str(c_file),
            "-o",
            str(elf_no_proof),
            "--wp",
            "--wp-proofcheck-root",
            str(WP_PROOFCHECK_ROOT),
            "--wp-timeout",
            "3",
            "--cert",
            str(cert_no_proof),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_fail.returncode != 0, f"Expected fail-closed without --rocq-proofs-dir, got rc=0: {res_fail.stdout}"
    assert not elf_no_proof.exists(), "Binary must NOT be produced when WP fails closed"
    cert_fail = json.loads(cert_no_proof.read_text(encoding="utf-8"))
    assert cert_fail["status"] == "rejected"
    assert cert_fail["failed_gate"] == "ub_and_spec_gate"

    # 2. Emit WP VCs via canonical patched share to extract exact smt2_sha256 for the unproved lemma VC
    wp_root = WP_PROOFCHECK_ROOT
    sys.path.insert(0, str(wp_root))
    from smt_cert.vc_to_rocq import export_rocq_skeleton
    from smt_cert.wp_certify import _canonical_vc_name, _prepare_patched_wp_share

    wp_share_work = tmp_path / "share_work"
    wp_share_work.mkdir()
    patched_share = _prepare_patched_wp_share(
        wp_root / "mlw_sync" / "canonical_mlw",
        wp_share_work,
        framac_bin="frama-c-verified",
    )
    wp_out_probe = tmp_path / "wp_out_probe"
    wp_out_probe.mkdir()
    probe = subprocess.run(
        [
            "frama-c-verified",
            "-machdep",
            "gcc_x86_64",
            "-enums",
            "int",
            "-cpp-extra-args=-U__GNUC__",
            "-wp",
            "-wp-share",
            str(patched_share),
            "-wp-no-qed",
            "-wp-prover",
            "cvc5,z3,alt-ergo",
            "-wp-run-all-provers",
            "-wp-timeout",
            "3",
            "-wp-cache",
            "none",
            "-wp-out",
            str(wp_out_probe),
            str(c_file),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert probe.returncode == 0, probe.stderr
    lemma_smts = [p for p in sorted(wp_out_probe.rglob("*CVC5*.smt2")) if "tri_product_even" in p.name]
    assert lemma_smts, f"Expected tri_product_even VC in {list(wp_out_probe.rglob('*.smt2'))}"

    lemma_smt = lemma_smts[0]
    smt_text = lemma_smt.read_text(encoding="utf-8")
    vc_name = _canonical_vc_name(lemma_smt)
    skel = export_rocq_skeleton(smt_text, vc_name)
    assert skel.ok is True, skel.error

    proofs_dir = tmp_path / "rocq_proofs"
    proofs_dir.mkdir()
    (proofs_dir / "tri_product_even.json").write_text(
        json.dumps(
            {
                "vc_relpath": lemma_smt.relative_to(wp_out_probe).as_posix(),
                "vc_name": skel.vc_name,
                "smt2_sha256": hashlib.sha256(smt_text.encode("utf-8")).hexdigest(),
                "theorem_name": skel.theorem_name,
                "helper_block": _CANARY_HELPER_BLOCK,
                "proof_body": _CANARY_PROOF_BODY,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )

    # 3. With --rocq-proofs-dir: MUST pass all gates and emit a verified x86_64-linux ELF!
    elf_ok = tmp_path / "canary_verified.elf"
    cert_ok_path = tmp_path / "cert_ok.json"
    res_ok = subprocess.run(
        [
            sys.executable,
            str(fc_script),
            str(c_file),
            "-o",
            str(elf_ok),
            "--wp",
            "--wp-proofcheck-root",
            str(WP_PROOFCHECK_ROOT),
            "--wp-timeout",
            "3",
            "--rocq-proofs-dir",
            str(proofs_dir),
            "--strategy-policy",
            "rules",
            "--cert",
            str(cert_ok_path),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_ok.returncode == 0, (
        f"Expected certified ELF with --rocq-proofs-dir:\nSTDOUT:{res_ok.stdout}\nSTDERR:{res_ok.stderr}"
    )
    assert elf_ok.is_file()
    cert_ok = json.loads(cert_ok_path.read_text(encoding="utf-8"))
    assert cert_ok["status"] == "certified"
    assert cert_ok["failed_gate"] is None
    assert cert_ok["compcert_compilation"]["compiled"] is True
    assert cert_ok["compcert_compilation"]["elf_arch_verified"] is True
    wp_pc = cert_ok["framac_verification"]["wp_proofcheck"]
    assert wp_pc["ok"] is True
    assert wp_pc["vcs_tier1_rocq_manual"] >= 1
    assert wp_pc["uncertified_vcs"] == 0
    assert wp_pc["admitted_count"] == 0
    assert wp_pc["unexpected_axioms_count"] == 0
    assert wp_pc["ethos_rejected"] == 0
    assert wp_pc["trust_step_count"] == 0
    assert len(wp_pc["manual_rocq_proofs"]) >= 1
    assert wp_pc["strategy_policy"] == "rules"
    assert wp_pc["winning_strategy_counts"].get("external_rocq_manual", 0) >= 1
    assert any(p["property"] == "lemma_tri_product_even" for p in wp_pc.get("wp_discharged_properties", []))

    # 4. Adding an unproved entry-point `requires` on `main` MUST STILL FAIL CLOSED
    #    even with the same valid --rocq-proofs-dir discharging lemma tri_product_even!
    bad_main_c = tmp_path / "inductive_canary_bad_main_req.c"
    bad_main_c.write_text(
        _INDUCTIVE_CANARY_C.replace(
            "int main(void) {",
            "/*@ requires x > 0; */\nint main(int x) {",
        ),
        encoding="utf-8",
        newline="\n",
    )
    elf_bad_req = tmp_path / "canary_bad_req.elf"
    cert_bad_req_path = tmp_path / "cert_bad_req.json"
    res_bad_req = subprocess.run(
        [
            sys.executable,
            str(fc_script),
            str(bad_main_c),
            "-o",
            str(elf_bad_req),
            "--wp",
            "--wp-proofcheck-root",
            str(WP_PROOFCHECK_ROOT),
            "--wp-timeout",
            "3",
            "--rocq-proofs-dir",
            str(proofs_dir),
            "--strategy-policy",
            "rules",
            "--cert",
            str(cert_bad_req_path),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_bad_req.returncode != 0, f"Expected fail-closed with unproved main requires:\n{res_bad_req.stdout}"
    assert not elf_bad_req.exists(), "Binary must NOT be emitted when main requires is unproved"
    cert_bad_req = json.loads(cert_bad_req_path.read_text(encoding="utf-8"))
    assert cert_bad_req["status"] == "rejected"
    assert cert_bad_req["failed_gate"] == "ub_and_spec_gate"


def test_ub_gate_discharges_synthetic_behavior_summary_iff_leaf_clauses_clean() -> None:
    """Frama-C IPBehavior (`default behavior` / `behavior <name>`) is cleared only when
    manual Rocq replay discharged a leaf property of that function and zero other
    properties of that function failed. `complete`/`disjoint` and unrelated functions
    always fail closed.
    """
    fc_mod = _load_fc_certc()

    ensures_prop = {
        "kind": "acsl_ensures",
        "status": "unknown",
        "function": "tri_double",
        "file": "/tmp/tri.c:7",
        "line": 7,
        "user_loc": True,
        "description": "ensures\n\\forall integer k; 0 <= k <= n ==> \\exists integer q; k * (k + 1) == 2 * q",
    }
    default_beh = {
        "kind": "acsl_behavior",
        "status": "unknown",
        "function": "tri_double",
        "file": "/tmp/tri.c:9-22",
        "line": 9,
        "user_loc": True,
        "description": "default behavior",
    }
    named_beh = {
        "kind": "acsl_behavior",
        "status": "unknown",
        "function": "tri_double",
        "file": "/tmp/tri.c:9-22",
        "line": 9,
        "user_loc": True,
        "description": "behavior positive",
    }
    wp_res = {
        "ok": True,
        "mlw_preflight_passed": True,
        "wp_goals_total": 8,
        "wp_trivial_qed_goals": 0,
        "vcs_tier1_rocq": 8,
        "vcs_tier1_rocq_manual": 1,
        "vcs_tier2_smt": 0,
        "uncertified_vcs": 0,
        "ethos_rejected": 0,
        "trust_step_count": 0,
        "admitted_count": 0,
        "unexpected_axioms_count": 0,
        "rocq_proofs_dir": "/tmp/proofs",
        "wp_discharged_properties": [
            {
                "property": "tri_double_ensures_3",
                "function": "tri_double",
                "file": "/tmp/tri.c",
                "line": 7,
                "kind": "acsl_ensures",
                "subkind": "ensures",
                "goals": ["typed_tri_double_ensures_3"],
                "discharged_by": ["tier1_rocq_manual"],
            }
        ],
    }

    # Positive: both `default behavior` and named `behavior positive` pass when all leaf clauses pass.
    ok_pos, summary_pos = fc_mod.evaluate_ub_and_spec_gate(
        [ensures_prop, default_beh, named_beh],
        wp_enabled=True,
        wp_proofcheck_result=wp_res,
    )
    assert ok_pos is True
    assert summary_pos["acsl_unproved"] == 0
    assert summary_pos["failing_properties"] == []

    # Negative 1: without --rocq-proofs-dir, default behavior MUST fail closed.
    ok_no_dir, _ = fc_mod.evaluate_ub_and_spec_gate(
        [ensures_prop, default_beh],
        wp_enabled=True,
        wp_proofcheck_result={**wp_res, "rocq_proofs_dir": None, "vcs_tier1_rocq_manual": 0},
    )
    assert ok_no_dir is False

    # Negative 2: default behavior on an UNRELATED function with no manual Rocq discharge MUST fail closed.
    other_fn_beh = {**default_beh, "function": "other_fn"}
    ok_other, sum_other = fc_mod.evaluate_ub_and_spec_gate(
        [ensures_prop, default_beh, other_fn_beh],
        wp_enabled=True,
        wp_proofcheck_result=wp_res,
    )
    assert ok_other is False
    assert sum_other["acsl_unproved"] == 1
    assert sum_other["failing_properties"][0]["function"] == "other_fn"

    # Negative 3: if ANY other property of tri_double fails (alarm or unproved ensures), default behavior MUST fail.
    bad_alarm = {
        "kind": "alarm",
        "status": "unknown",
        "function": "tri_double",
        "file": "/tmp/tri.c:18",
        "line": 18,
        "user_loc": True,
        "description": "signed_overflow",
    }
    ok_alarm, sum_alarm = fc_mod.evaluate_ub_and_spec_gate(
        [ensures_prop, default_beh, bad_alarm],
        wp_enabled=True,
        wp_proofcheck_result=wp_res,
    )
    assert ok_alarm is False
    assert sum_alarm["alarms_unproved"] == 1
    assert sum_alarm["acsl_unproved"] == 1

    # Negative 4: `complete` and `disjoint` behaviors are NEVER treated as synthetic summaries.
    for clause_desc in ("complete behaviors positive;", "disjoint behaviors positive, negative;"):
        real_beh_clause = {**default_beh, "description": clause_desc}
        ok_clause, _ = fc_mod.evaluate_ub_and_spec_gate(
            [ensures_prop, default_beh, real_beh_clause],
            wp_enabled=True,
            wp_proofcheck_result=wp_res,
        )
        assert ok_clause is False, clause_desc

    # Negative 5: `status == "invalid"` on default behavior MUST NEVER be discharged.
    ok_inv, _ = fc_mod.evaluate_ub_and_spec_gate(
        [ensures_prop, {**default_beh, "status": "invalid"}],
        wp_enabled=True,
        wp_proofcheck_result=wp_res,
    )
    assert ok_inv is False
