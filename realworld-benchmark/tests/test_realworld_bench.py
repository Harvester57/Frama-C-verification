"""Host QA test suite for the real-world C benchmark campaign."""

from __future__ import annotations

import json
import pathlib
import re
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = BENCH_DIR / "corpus_manifest.json"
REPORT_PATH = BENCH_DIR / "reports" / "realworld_bench_report.json"
DOCKERFILE_PATH = BENCH_DIR / "Dockerfile.corpus"
README_PATH = BENCH_DIR / "README.md"
TRIAGE_PATH = BENCH_DIR / "SOUNDNESS_TRIAGE.md"
SCALING_PATH = BENCH_DIR / "SCALING_PROFILE.md"

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\u2600-\u27bf\ufe0f]+")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def load_json(path: pathlib.Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))  # type: ignore[no-any-return]


def test_manifest_integrity_and_coverage() -> None:
    manifest = load_json(MANIFEST_PATH)
    assert manifest["schema_version"] == "1.0"
    assert manifest["docker_image"] == "framac-realworld-corpus:local"

    sources = manifest["sources"]
    for key in ("oscs", "tweetnacl", "mbedtls", "freertos", "musl", "sqlite"):
        assert key in sources, f"missing source {key}"
        src = sources[key]
        assert src.get("commit"), f"missing commit for {key}"
        assert src.get("license"), f"missing license for {key}"
        has_sha = bool(src.get("archive_sha256") or src.get("file_sha256"))
        assert has_sha, f"missing sha256 for {key}"

    dockerfile = DOCKERFILE_PATH.read_text(encoding="utf-8")
    for key, src in sources.items():
        if "archive_sha256" in src:
            assert src["archive_sha256"] in dockerfile, f"SHA-256 for {key} not pinned in Dockerfile.corpus"
        if "file_sha256" in src:
            for fname, digest in src["file_sha256"].items():
                assert digest in dockerfile, f"SHA-256 for {key}/{fname} not pinned in Dockerfile.corpus"

    targets = manifest["targets"]
    assert len(targets) == 19
    families = {t["family"] for t in targets}
    assert families == {"oscs", "mbedtls_tweetnacl", "freertos", "musl", "sqlite"}
    oscs_count = sum(1 for t in targets if t["family"] == "oscs")
    assert oscs_count >= 8

    buckets = {t["loc_bucket"] for t in targets}
    assert buckets == {"<5k", "5k-15k", "15k-30k", "30k-50k+"}
    assert max(t["raw_loc"] for t in targets) >= 50000

    for t in targets:
        assert t["raw_loc"] > 0, f"raw_loc missing for {t['id']}"
        assert t["cil_statements"] > 0, f"cil_statements missing for {t['id']}"
        assert t["cil_functions"] > 0, f"cil_functions missing for {t['id']}"
        if t["loc_bucket"] == "30k-50k+":
            assert t["timeout_seconds"] >= 600
        else:
            assert t["timeout_seconds"] >= 300


def test_report_schema_completeness() -> None:
    manifest = load_json(MANIFEST_PATH)
    report = load_json(REPORT_PATH)

    for key in (
        "metadata",
        "corpus",
        "skipped",
        "results",
        "axis1_soundness",
        "axis2_stability",
        "axis3_scaling",
    ):
        assert key in report, f"missing top-level key {key}"

    assert report["metadata"]["target_count"] == len(manifest["targets"])
    assert report["metadata"]["paired_runs_count"] == len(report["results"])
    assert report["metadata"]["paired_runs_count"] == 68
    assert report["metadata"]["build_seconds"] is not None
    assert report["metadata"]["build_seconds"] > 0

    # Every manifest target matches report corpus metrics
    rep_corpus = {t["id"]: t for t in report["corpus"]}
    for mt in manifest["targets"]:
        rt = rep_corpus[mt["id"]]
        assert rt["raw_loc"] == mt["raw_loc"]
        assert rt["cil_statements"] == mt["cil_statements"]

    # 32 per-domain ablation pairs (8 domains x 4 scaling targets)
    ab_pairs = report["axis3_scaling"]["domain_ablation_pairs"]
    assert len(ab_pairs) == 32
    ab_summary = report["axis3_scaling"]["domain_ablation_summary"]
    assert set(ab_summary.keys()) == {
        "sign",
        "equality",
        "symbolic-locs",
        "taint",
        "octagon",
        "gauges",
        "bitwise",
        "multidim",
    }


def test_zero_unexpected_core_regressions() -> None:
    report = load_json(REPORT_PATH)

    # Profile A (core-eva-rte): 19/19 pass with low overhead and full RSS/GC telemetry
    core_rows = [r for r in report["results"] if r["profile"] == "core-eva-rte"]
    assert len(core_rows) == 19
    for row in core_rows:
        assert row["vanilla"]["exit_code"] == 0, f"vanilla core failed on {row['target_id']}"
        assert row["verified"]["exit_code"] == 0, f"verified core failed on {row['target_id']}"
        assert row["ratios"]["wall_median_ratio"] is not None
        assert row["ratios"]["rss_median_ratio"] is not None
        assert row["vanilla"]["gc_median"] is not None
        assert row["verified"]["gc_median"] is not None

    core_prof = report["axis3_scaling"]["by_profile"]["core-eva-rte"]
    assert core_prof["completed_pairs"] == 19
    assert core_prof["wall_ratio_median"] < 1.15
    assert core_prof["rss_ratio_median"] < 1.10

    # Profile C (wp-and-slicing): all 8 completing pairs preserve 100% of WP proofs & PDG
    wp_rows = [
        r
        for r in report["results"]
        if r["profile"] == "wp-and-slicing" and r["vanilla"]["exit_code"] == 0 and r["verified"]["exit_code"] == 0
    ]
    assert len(wp_rows) == 8
    for row in wp_rows:
        v_wp = row["vanilla"]["eva_wp"]
        w_wp = row["verified"]["eva_wp"]
        assert w_wp["wp_goals_proved"] == v_wp["wp_goals_proved"], f"WP VC regression on {row['target_id']}"
        assert w_wp["wp_goals_total"] == v_wp["wp_goals_total"]
        assert w_wp["pdg_computed"] is True

    # Every reverse-direction pair is explicitly classified in SOUNDNESS_TRIAGE.md
    triage_text = TRIAGE_PATH.read_text(encoding="utf-8")
    for ev in report["axis1_soundness"]["reverse_events"]:
        assert ev["target_id"] in triage_text, (
            f"reverse delta target {ev['target_id']} not triaged in SOUNDNESS_TRIAGE.md"
        )
    # Explicitly verify both verified_bitwise.ml adapter bugs are documented transparently
    assert "Adapter Bug #1" in triage_text
    assert "Adapter Bug #2" in triage_text
    assert "verified_bitwise.ml" in triage_text


def test_docs_numerical_consistency() -> None:
    report = load_json(REPORT_PATH)
    readme = README_PATH.read_text(encoding="utf-8")
    scaling = SCALING_PATH.read_text(encoding="utf-8")

    tot_loc = sum(t["raw_loc"] for t in report["corpus"])
    tot_cil = sum(t["cil_statements"] for t in report["corpus"])
    assert f"{tot_loc:,}" in readme
    assert f"{tot_cil:,}" in readme

    by_prof = report["axis3_scaling"]["by_profile"]
    for prof in (
        "core-eva-rte",
        "wp-and-slicing",
        "full-domains-eva-no-multidim",
        "full-domains-eva",
    ):
        med = f"{by_prof[prof]['wall_ratio_median']:.4f}x"
        rss = f"{by_prof[prof]['rss_ratio_median']:.4f}x"
        assert med in readme, f"missing {prof} wall median {med} in README.md"
        assert rss in readme, f"missing {prof} RSS median {rss} in README.md"
        assert med in scaling, f"missing {prof} wall median {med} in SCALING_PROFILE.md"

    ab = report["axis3_scaling"]["domain_ablation_summary"]
    for dom in ("multidim", "bitwise", "equality", "octagon", "gauges", "sign"):
        med = f"{ab[dom]['wall_ratio_median']:.4f}x"
        assert med in scaling, f"missing ablation wall median {med} for {dom} in SCALING_PROFILE.md"


def test_hygiene_lf_links_and_no_emojis() -> None:
    text_exts = {".md", ".py", ".sh", ".json", ".c", ".h", ".corpus"}
    for path in BENCH_DIR.rglob("*"):
        if not path.is_file():
            continue
        if path.suffix not in text_exts and path.name != "Dockerfile.corpus":
            continue
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending found in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {path}"

    for md_path in BENCH_DIR.glob("*.md"):
        content = md_path.read_text(encoding="utf-8")
        for target in MD_LINK_RE.findall(content):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-explicit relative link '{target}' in {md_path.name}"
            rel_no_anchor = target.split("#", 1)[0]
            resolved = (md_path.parent / rel_no_anchor).resolve()
            assert resolved.exists(), f"broken relative link '{target}' in {md_path.name} -> {resolved}"
