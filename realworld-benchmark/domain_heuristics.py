#!/usr/bin/env python3
"""Cost-aware domain search, 1-minimal failure isolation, Pareto frontiers,
and coverage-drop soundness anomaly flagging for Frama-C/Eva benchmarks.

Generalizes Heurix Algorithm 1 (Mattar et al., SAS 2026) while addressing three
observed limitations:
1. Cost-blindness: supports wall-time budgets, alarm-per-second thresholds, and
   penalized ``alarms + cost_weight * wall_s`` objectives.
2. Decremental timeout fragility: recovers cleanly when the initial all-on
   domain set times out or crashes.
3. Unsoundness-blind alarm minimization: flags and optionally guards against
   configurations where alarm reductions coincide with reachable-statement
   coverage drops or domain crashes.
"""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import tempfile
from collections import deque
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

BASE_DOMAIN = "cvalue"

CANDIDATE_DOMAINS: tuple[str, ...] = (
    "sign",
    "equality",
    "symbolic-locs",
    "taint",
    "octagon",
    "gauges",
    "bitwise",
    "multidim",
)

VANILLA_DOMAIN_NAME: dict[str, str] = {
    "cvalue": "cvalue",
    "sign": "sign",
    "equality": "equality",
    "symbolic-locs": "symbolic-locations",
    "taint": "taint",
    "octagon": "octagon",
    "gauges": "gauges",
    "bitwise": "bitwise",
    "multidim": "multidim",
}

VERIFIED_DOMAIN_NAME: dict[str, str] = {
    "cvalue": "cvalue",
    "sign": "verified-sign",
    "equality": "verified-equality",
    "symbolic-locs": "verified-symbolic-locs",
    "taint": "verified-taint",
    "octagon": "verified-octagon",
    "gauges": "verified-gauges",
    "bitwise": "verified-bitwise",
    "multidim": "verified-multidim",
}


def canonical_domain_subset(domains: Iterable[str]) -> tuple[str, ...]:
    """Normalize a domain subset to ``('cvalue', ...)`` with deterministic ordering."""
    seen: set[str] = set()
    extras: list[str] = []
    for raw in domains:
        key = raw.strip()
        if not key or key == BASE_DOMAIN or key in seen:
            continue
        if key not in VANILLA_DOMAIN_NAME:
            raise ValueError(f"Unknown Eva domain key: {key}")
        seen.add(key)
        extras.append(key)
    order_index = {d: i for i, d in enumerate(CANDIDATE_DOMAINS)}
    extras.sort(key=lambda d: order_index.get(d, len(CANDIDATE_DOMAINS)))
    return (BASE_DOMAIN, *extras)


def format_eva_domains_flag(domains: Sequence[str], mode: str) -> str:
    """Format canonical domain keys as a Frama-C ``-eva-domains`` argument."""
    table = VERIFIED_DOMAIN_NAME if mode == "verified" else VANILLA_DOMAIN_NAME
    canon = canonical_domain_subset(domains)
    return ",".join(table[d] for d in canon)


def extract_ocaml_backtrace(stdout: str, stderr: str, *, max_frames: int = 12) -> tuple[str, ...]:
    """Extract top OCaml exception and backtrace frames from combined output."""
    lines = (stdout + "\n" + stderr).splitlines()
    frames: list[str] = []
    frame_re = re.compile(
        r"(?:Fatal error:|Raised at|Called from|Re-raised at|Unexpected error|\[kernel\]\s+Current source was:)"
    )
    for line in lines:
        s = line.strip()
        if frame_re.search(s):
            frames.append(s[:240])
            if len(frames) >= max_frames:
                break
    return tuple(frames)


@dataclass(frozen=True)
class DomainEvalRecord:
    """Measured result of evaluating one Eva domain subset on a target."""

    domains: tuple[str, ...]
    exit_code: int
    timed_out: bool
    wall_s: float
    rss_mib: float | None
    alarms_total: int
    sure_alarms: int
    statements_reached: int | None
    statements_total: int | None
    exception_class: str | None
    exception_excerpt: str
    property_statuses: dict[str, int] = field(default_factory=dict)
    backtrace_top: tuple[str, ...] = ()

    @property
    def succeeded(self) -> bool:
        return self.exit_code == 0 and not self.timed_out

    def to_dict(self) -> dict[str, Any]:
        return {
            "domains": list(self.domains),
            "exit_code": self.exit_code,
            "timed_out": self.timed_out,
            "succeeded": self.succeeded,
            "wall_s": round(self.wall_s, 4),
            "rss_mib": self.rss_mib,
            "alarms_total": self.alarms_total,
            "sure_alarms": self.sure_alarms,
            "statements_reached": self.statements_reached,
            "statements_total": self.statements_total,
            "exception_class": self.exception_class,
            "exception_excerpt": self.exception_excerpt,
            "property_statuses": dict(self.property_statuses),
            "backtrace_top": list(self.backtrace_top),
        }


@dataclass(frozen=True)
class DomainAnomaly:
    """Classified soundness, coverage, or stability anomaly relative to baseline."""

    kind: str
    severity_hint: str
    domains: tuple[str, ...]
    baseline_domains: tuple[str, ...]
    alarm_delta: int | None
    reachable_stmt_delta: int | None
    wall_delta_s: float
    exception_class: str | None
    summary: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "severity_hint": self.severity_hint,
            "domains": list(self.domains),
            "baseline_domains": list(self.baseline_domains),
            "alarm_delta": self.alarm_delta,
            "reachable_stmt_delta": self.reachable_stmt_delta,
            "wall_delta_s": round(self.wall_delta_s, 4),
            "exception_class": self.exception_class,
            "summary": self.summary,
        }


@dataclass(frozen=True)
class ParetoPoint:
    """A non-dominated (wall_s, alarms_total) configuration on the Pareto frontier."""

    domains: tuple[str, ...]
    wall_s: float
    alarms_total: int
    statements_reached: int | None
    alarm_reduction_vs_baseline: int | None
    extra_wall_s_vs_baseline: float | None
    alarms_removed_per_extra_sec: float | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "domains": list(self.domains),
            "wall_s": round(self.wall_s, 4),
            "alarms_total": self.alarms_total,
            "statements_reached": self.statements_reached,
            "alarm_reduction_vs_baseline": self.alarm_reduction_vs_baseline,
            "extra_wall_s_vs_baseline": (
                round(self.extra_wall_s_vs_baseline, 4) if self.extra_wall_s_vs_baseline is not None else None
            ),
            "alarms_removed_per_extra_sec": (
                round(self.alarms_removed_per_extra_sec, 4) if self.alarms_removed_per_extra_sec is not None else None
            ),
        }


@dataclass(frozen=True)
class SearchResult:
    """Structured output of a cost-aware decremental or incremental domain search."""

    mode: str
    selected_domains: tuple[str, ...]
    selected_record: DomainEvalRecord
    baseline_record: DomainEvalRecord
    steps: tuple[dict[str, Any], ...]
    all_evaluations: tuple[DomainEvalRecord, ...]
    pareto_frontier: tuple[ParetoPoint, ...]
    anomalies: tuple[DomainAnomaly, ...]
    coverage_guarded_domains: tuple[str, ...] = ()
    fallback_filtered_domains: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "selected_domains": list(self.selected_domains),
            "selected_record": self.selected_record.to_dict(),
            "baseline_record": self.baseline_record.to_dict(),
            "steps": list(self.steps),
            "all_evaluations": [r.to_dict() for r in self.all_evaluations],
            "pareto_frontier": [p.to_dict() for p in self.pareto_frontier],
            "anomalies": [a.to_dict() for a in self.anomalies],
            "coverage_guarded_domains": list(self.coverage_guarded_domains),
            "fallback_filtered_domains": list(self.fallback_filtered_domains),
        }


@dataclass(frozen=True)
class FailureMinimizationResult:
    """Output of 1-minimal failure/timeout domain subset isolation."""

    reproduced: bool
    initial_domains: tuple[str, ...]
    initial_record: DomainEvalRecord
    minimal_domains: tuple[str, ...]
    minimal_record: DomainEvalRecord
    steps: tuple[dict[str, Any], ...]
    all_evaluations: tuple[DomainEvalRecord, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "reproduced": self.reproduced,
            "initial_domains": list(self.initial_domains),
            "initial_record": self.initial_record.to_dict(),
            "minimal_domains": list(self.minimal_domains),
            "minimal_record": self.minimal_record.to_dict(),
            "steps": list(self.steps),
            "all_evaluations": [r.to_dict() for r in self.all_evaluations],
        }


DomainEvalFn = Callable[[tuple[str, ...]], DomainEvalRecord]


def is_coverage_drop_with_alarm_drop(baseline: DomainEvalRecord, trial: DomainEvalRecord) -> bool:
    """True when ``trial`` drops both reachable statements and alarms relative to ``baseline``."""
    if not baseline.succeeded or not trial.succeeded:
        return False
    if baseline.statements_reached is None or trial.statements_reached is None:
        return False
    return trial.statements_reached < baseline.statements_reached and trial.alarms_total < baseline.alarms_total


def classify_domain_anomaly(
    baseline: DomainEvalRecord,
    trial: DomainEvalRecord,
) -> DomainAnomaly | None:
    """Classify soundness, coverage, or stability anomalies of ``trial`` vs ``baseline``."""
    if trial.domains == baseline.domains or not baseline.succeeded:
        return None
    wall_delta = trial.wall_s - baseline.wall_s
    if trial.timed_out:
        return DomainAnomaly(
            kind="timeout_amplification",
            severity_hint="medium",
            domains=trial.domains,
            baseline_domains=baseline.domains,
            alarm_delta=None,
            reachable_stmt_delta=None,
            wall_delta_s=wall_delta,
            exception_class=trial.exception_class or "Timeout",
            summary=f"Domains {list(trial.domains)} timed out ({trial.wall_s:.2f}s) while baseline succeeded.",
        )
    if not trial.succeeded:
        return DomainAnomaly(
            kind="domain_crash_or_error",
            severity_hint="high",
            domains=trial.domains,
            baseline_domains=baseline.domains,
            alarm_delta=None,
            reachable_stmt_delta=None,
            wall_delta_s=wall_delta,
            exception_class=trial.exception_class,
            summary=(
                f"Domains {list(trial.domains)} failed with exit {trial.exit_code} "
                f"({trial.exception_class or 'unknown'}) while baseline succeeded."
            ),
        )

    alarm_delta = trial.alarms_total - baseline.alarms_total
    stmt_delta: int | None = None
    if baseline.statements_reached is not None and trial.statements_reached is not None:
        stmt_delta = trial.statements_reached - baseline.statements_reached

    if stmt_delta is not None and stmt_delta < 0 and alarm_delta < 0:
        return DomainAnomaly(
            kind="coverage_drop_with_alarm_drop",
            severity_hint="high",
            domains=trial.domains,
            baseline_domains=baseline.domains,
            alarm_delta=alarm_delta,
            reachable_stmt_delta=stmt_delta,
            wall_delta_s=wall_delta,
            exception_class=None,
            summary=(
                f"Domains {list(trial.domains)} reduced alarms by {-alarm_delta} while dropping "
                f"{-stmt_delta} reachable statements; triage against concrete oracle for silent path cut."
            ),
        )
    if stmt_delta is not None and stmt_delta < 0:
        return DomainAnomaly(
            kind="coverage_drop_only",
            severity_hint="medium",
            domains=trial.domains,
            baseline_domains=baseline.domains,
            alarm_delta=alarm_delta,
            reachable_stmt_delta=stmt_delta,
            wall_delta_s=wall_delta,
            exception_class=None,
            summary=(
                f"Domains {list(trial.domains)} dropped {-stmt_delta} reachable statements "
                f"(alarm delta {alarm_delta:+d}); check dead-path pruning vs unsoundness."
            ),
        )
    if alarm_delta < 0:
        return DomainAnomaly(
            kind="alarm_drop_precision_gain",
            severity_hint="info",
            domains=trial.domains,
            baseline_domains=baseline.domains,
            alarm_delta=alarm_delta,
            reachable_stmt_delta=stmt_delta,
            wall_delta_s=wall_delta,
            exception_class=None,
            summary=(
                f"Domains {list(trial.domains)} reduced alarms by {-alarm_delta} "
                f"without coverage loss (wall delta {wall_delta:+.2f}s)."
            ),
        )
    return None


def analyze_domain_sweep_anomalies(
    baseline: DomainEvalRecord,
    records: Iterable[DomainEvalRecord],
) -> tuple[DomainAnomaly, ...]:
    """Return deduplicated anomalies across evaluated domain records."""
    seen: set[tuple[str, tuple[str, ...]]] = set()
    out: list[DomainAnomaly] = []
    for rec in records:
        anom = classify_domain_anomaly(baseline, rec)
        if anom is None:
            continue
        key = (anom.kind, anom.domains)
        if key not in seen:
            seen.add(key)
            out.append(anom)
    severity_order = {"high": 0, "medium": 1, "info": 2}
    out.sort(key=lambda a: (severity_order.get(a.severity_hint, 9), a.kind, a.domains))
    return tuple(out)


def compute_pareto_frontier(
    records: Iterable[DomainEvalRecord],
    baseline: DomainEvalRecord | None = None,
) -> tuple[ParetoPoint, ...]:
    """Compute the non-dominated ``(wall_s, alarms_total)`` frontier over succeeding runs."""
    by_domains: dict[tuple[str, ...], DomainEvalRecord] = {}
    for rec in records:
        if not rec.succeeded:
            continue
        prev = by_domains.get(rec.domains)
        if prev is None or rec.wall_s < prev.wall_s:
            by_domains[rec.domains] = rec

    ordered = sorted(by_domains.values(), key=lambda r: (r.wall_s, r.alarms_total, len(r.domains), r.domains))
    frontier: list[ParetoPoint] = []
    best_alarms: int | None = None
    for rec in ordered:
        if best_alarms is not None and rec.alarms_total >= best_alarms:
            continue
        best_alarms = rec.alarms_total
        alarm_red: int | None = None
        extra_wall: float | None = None
        rate: float | None = None
        if baseline is not None and baseline.succeeded:
            alarm_red = baseline.alarms_total - rec.alarms_total
            extra_wall = rec.wall_s - baseline.wall_s
            if alarm_red > 0:
                rate = alarm_red / max(extra_wall, 0.01)
            else:
                rate = 0.0
        frontier.append(
            ParetoPoint(
                domains=rec.domains,
                wall_s=rec.wall_s,
                alarms_total=rec.alarms_total,
                statements_reached=rec.statements_reached,
                alarm_reduction_vs_baseline=alarm_red,
                extra_wall_s_vs_baseline=extra_wall,
                alarms_removed_per_extra_sec=rate,
            )
        )
    return tuple(frontier)


def _make_cached_eval(
    eval_fn: DomainEvalFn,
    cache: dict[tuple[str, ...], DomainEvalRecord],
    eval_order: list[tuple[str, ...]],
) -> DomainEvalFn:
    def _wrapped(domains: tuple[str, ...]) -> DomainEvalRecord:
        canon = canonical_domain_subset(domains)
        if canon not in cache:
            cache[canon] = eval_fn(canon)
            eval_order.append(canon)
        return cache[canon]

    return _wrapped


def cost_aware_decremental_search(
    candidates: Sequence[str],
    eval_fn: DomainEvalFn,
    *,
    baseline: DomainEvalRecord | None = None,
    alarm_tolerance: int = 0,
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    guard_coverage: bool = True,
) -> SearchResult:
    """Cost-aware and coverage-safe generalization of Heurix Algorithm 1 (Decremental)."""
    cache: dict[tuple[str, ...], DomainEvalRecord] = {}
    eval_order: list[tuple[str, ...]] = []
    if baseline is not None:
        base_canon = canonical_domain_subset(baseline.domains)
        cache[base_canon] = baseline
        eval_order.append(base_canon)
    cached_eval = _make_cached_eval(eval_fn, cache, eval_order)

    base_rec = cached_eval((BASE_DOMAIN,))
    ordered_cands = [d for d in candidates if d != BASE_DOMAIN]
    current_cands = list(ordered_cands)
    current_domains = canonical_domain_subset(current_cands)
    best_rec = cached_eval(current_domains)

    steps: list[dict[str, Any]] = []
    guarded_domains: list[str] = []
    fallback_filtered: list[str] = []

    def _run_decremental_pass(
        active: list[str], cur_best: DomainEvalRecord, pass_label: str
    ) -> tuple[list[str], DomainEvalRecord, bool]:
        recovered_mid_pass = False
        for cand in list(active):
            trial_list = [d for d in active if d != cand]
            trial_domains = canonical_domain_subset(trial_list)
            trial_rec = cached_eval(trial_domains)

            accepted = False
            reason = "kept_for_alarm_reduction"

            if not cur_best.succeeded and trial_rec.succeeded:
                accepted = True
                recovered_mid_pass = True
                reason = "recovered_from_failure"
            elif not cur_best.succeeded and not trial_rec.succeeded:
                accepted = False
                reason = "still_failing"
            elif cur_best.succeeded and not trial_rec.succeeded:
                accepted = False
                reason = "trial_failed"
            else:
                best_guarded = guard_coverage and is_coverage_drop_with_alarm_drop(base_rec, cur_best)
                trial_guarded = guard_coverage and is_coverage_drop_with_alarm_drop(base_rec, trial_rec)
                if best_guarded and not trial_guarded:
                    accepted = True
                    reason = "cleared_coverage_drop_guard"
                    guarded_domains.append(cand)
                elif not best_guarded and trial_guarded:
                    accepted = False
                    reason = "blocked_by_coverage_drop_guard"
                elif max_wall_s is not None and cur_best.wall_s > max_wall_s and trial_rec.wall_s <= max_wall_s:
                    accepted = True
                    reason = "restored_wall_budget"
                elif max_wall_s is not None and cur_best.wall_s <= max_wall_s and trial_rec.wall_s > max_wall_s:
                    accepted = False
                    reason = "exceeded_wall_budget"
                elif trial_rec.alarms_total <= cur_best.alarms_total + alarm_tolerance:
                    accepted = True
                    reason = "pruned_within_alarm_tolerance"
                elif cost_weight > 0.0:
                    best_obj = cur_best.alarms_total + cost_weight * cur_best.wall_s
                    trial_obj = trial_rec.alarms_total + cost_weight * trial_rec.wall_s
                    if trial_obj <= best_obj:
                        accepted = True
                        reason = "pruned_by_cost_weight"

            steps.append(
                {
                    "pass": pass_label,
                    "candidate": cand,
                    "action": "drop",
                    "accepted": accepted,
                    "reason": reason,
                    "trial_domains": list(trial_domains),
                    "trial_succeeded": trial_rec.succeeded,
                    "trial_alarms": trial_rec.alarms_total,
                    "trial_wall_s": round(trial_rec.wall_s, 4),
                    "best_alarms_before": cur_best.alarms_total,
                    "best_wall_s_before": round(cur_best.wall_s, 4),
                }
            )
            if accepted:
                active = trial_list
                cur_best = trial_rec
        return active, cur_best, recovered_mid_pass

    current_cands, best_rec, recovered = _run_decremental_pass(current_cands, best_rec, "primary")

    # If the primary pass recovered from an initial failure mid-pass, earlier candidates
    # were only skipped while the subset was still failing; prune them now.
    if recovered and best_rec.succeeded and current_cands:
        current_cands, best_rec, _ = _run_decremental_pass(current_cands, best_rec, "post_recovery_prune")

    # Multi-domain failure fallback: if >=2 domains independently fail, the primary
    # single-drop pass remains stuck on a failing subset. Filter individually failing
    # domains via singleton probes and re-run decremental over the safe candidates.
    if not best_rec.succeeded and base_rec.succeeded:
        safe_cands: list[str] = []
        for cand in ordered_cands:
            s_rec = cached_eval((BASE_DOMAIN, cand))
            if s_rec.succeeded:
                safe_cands.append(cand)
            else:
                fallback_filtered.append(cand)
        if safe_cands:
            safe_domains = canonical_domain_subset(safe_cands)
            safe_best = cached_eval(safe_domains)
            current_cands, best_rec, rec2 = _run_decremental_pass(
                safe_cands, safe_best, "fallback_after_singleton_filter"
            )
            if rec2 and best_rec.succeeded and current_cands:
                current_cands, best_rec, _ = _run_decremental_pass(current_cands, best_rec, "post_fallback_prune")
        if not best_rec.succeeded:
            current_cands = []
            best_rec = base_rec

    all_evals = tuple(cache[k] for k in eval_order)
    frontier = compute_pareto_frontier(all_evals, baseline=base_rec)
    anomalies = analyze_domain_sweep_anomalies(base_rec, all_evals)

    return SearchResult(
        mode="decremental",
        selected_domains=canonical_domain_subset(current_cands),
        selected_record=best_rec,
        baseline_record=base_rec,
        steps=tuple(steps),
        all_evaluations=all_evals,
        pareto_frontier=frontier,
        anomalies=anomalies,
        coverage_guarded_domains=tuple(guarded_domains),
        fallback_filtered_domains=tuple(fallback_filtered),
    )


def cost_aware_incremental_search(
    candidates: Sequence[str],
    eval_fn: DomainEvalFn,
    *,
    baseline: DomainEvalRecord | None = None,
    min_alarms_per_second: float = 0.0,
    max_wall_s: float | None = None,
    guard_coverage: bool = True,
) -> SearchResult:
    """Cost-aware and coverage-safe generalization of Heurix Algorithm 1 (Incremental)."""
    cache: dict[tuple[str, ...], DomainEvalRecord] = {}
    eval_order: list[tuple[str, ...]] = []
    if baseline is not None:
        base_canon = canonical_domain_subset(baseline.domains)
        cache[base_canon] = baseline
        eval_order.append(base_canon)
    cached_eval = _make_cached_eval(eval_fn, cache, eval_order)

    base_rec = cached_eval((BASE_DOMAIN,))
    active: list[str] = []
    best_rec = base_rec
    steps: list[dict[str, Any]] = []
    guarded_domains: list[str] = []

    for cand in [d for d in candidates if d != BASE_DOMAIN]:
        trial_list = [*active, cand]
        trial_domains = canonical_domain_subset(trial_list)
        trial_rec = cached_eval(trial_domains)

        accepted = False
        reason = "no_alarm_reduction"
        if not trial_rec.succeeded:
            reason = "trial_failed"
        elif guard_coverage and is_coverage_drop_with_alarm_drop(base_rec, trial_rec):
            reason = "blocked_by_coverage_drop_guard"
            guarded_domains.append(cand)
        elif max_wall_s is not None and trial_rec.wall_s > max_wall_s:
            reason = "exceeded_wall_budget"
        elif trial_rec.alarms_total < best_rec.alarms_total:
            alarm_gain = best_rec.alarms_total - trial_rec.alarms_total
            extra_wall = max(trial_rec.wall_s - best_rec.wall_s, 0.01)
            gain_rate = alarm_gain / extra_wall
            if gain_rate >= min_alarms_per_second:
                accepted = True
                reason = "added_for_cost_effective_alarm_reduction"
            else:
                reason = "below_min_alarms_per_second"

        steps.append(
            {
                "pass": "incremental",
                "candidate": cand,
                "action": "add",
                "accepted": accepted,
                "reason": reason,
                "trial_domains": list(trial_domains),
                "trial_succeeded": trial_rec.succeeded,
                "trial_alarms": trial_rec.alarms_total,
                "trial_wall_s": round(trial_rec.wall_s, 4),
                "best_alarms_before": best_rec.alarms_total,
                "best_wall_s_before": round(best_rec.wall_s, 4),
            }
        )
        if accepted:
            active = trial_list
            best_rec = trial_rec

    all_evals = tuple(cache[k] for k in eval_order)
    frontier = compute_pareto_frontier(all_evals, baseline=base_rec)
    anomalies = analyze_domain_sweep_anomalies(base_rec, all_evals)

    return SearchResult(
        mode="incremental",
        selected_domains=canonical_domain_subset(active),
        selected_record=best_rec,
        baseline_record=base_rec,
        steps=tuple(steps),
        all_evaluations=all_evals,
        pareto_frontier=frontier,
        anomalies=anomalies,
        coverage_guarded_domains=tuple(guarded_domains),
    )


def minimize_failure_subset(
    initial_domains: Sequence[str],
    eval_fn: DomainEvalFn,
    *,
    match_exception_class: bool = True,
) -> FailureMinimizationResult:
    """Find a 1-minimal failing or timing-out domain subset via greedy dropping."""
    cache: dict[tuple[str, ...], DomainEvalRecord] = {}
    eval_order: list[tuple[str, ...]] = []
    cached_eval = _make_cached_eval(eval_fn, cache, eval_order)

    init_canon = canonical_domain_subset(initial_domains)
    init_rec = cached_eval(init_canon)
    if init_rec.succeeded:
        return FailureMinimizationResult(
            reproduced=False,
            initial_domains=init_canon,
            initial_record=init_rec,
            minimal_domains=init_canon,
            minimal_record=init_rec,
            steps=(),
            all_evaluations=(init_rec,),
        )

    def _matches(rec: DomainEvalRecord) -> bool:
        if rec.succeeded:
            return False
        if not match_exception_class:
            return True
        return rec.timed_out == init_rec.timed_out and rec.exception_class == init_rec.exception_class

    active = [d for d in init_canon if d != BASE_DOMAIN]
    cur_rec = init_rec
    steps: list[dict[str, Any]] = []

    for cand in list(active):
        trial_list = [d for d in active if d != cand]
        trial_domains = canonical_domain_subset(trial_list)
        trial_rec = cached_eval(trial_domains)
        preserved = _matches(trial_rec)
        steps.append(
            {
                "candidate": cand,
                "action": "drop",
                "accepted": preserved,
                "reason": "failure_preserved" if preserved else "failure_disappeared",
                "trial_domains": list(trial_domains),
                "trial_exit_code": trial_rec.exit_code,
                "trial_timed_out": trial_rec.timed_out,
                "trial_exception_class": trial_rec.exception_class,
                "trial_wall_s": round(trial_rec.wall_s, 4),
            }
        )
        if preserved:
            active = trial_list
            cur_rec = trial_rec

    all_evals = tuple(cache[k] for k in eval_order)
    return FailureMinimizationResult(
        reproduced=True,
        initial_domains=init_canon,
        initial_record=init_rec,
        minimal_domains=canonical_domain_subset(active),
        minimal_record=cur_rec,
        steps=tuple(steps),
        all_evaluations=all_evals,
    )


def check_c99_concrete_oracle(
    c_files: Sequence[str],
    cwd: str,
    *,
    extra_cflags: Sequence[str] = (),
    timeout_s: int = 30,
) -> dict[str, Any]:
    """Compile and execute concrete C99 sources under GCC ASan+UBSan for UB-free triage."""
    with tempfile.TemporaryDirectory(prefix="fc_c99_oracle_") as tmpdir:
        exe_path = pathlib.Path(tmpdir) / "oracle_bin"
        compile_cmd = [
            "gcc",
            "-std=c99",
            "-O0",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
            *extra_cflags,
            *c_files,
            "-o",
            str(exe_path),
            "-lm",
        ]
        c_proc = subprocess.run(
            compile_cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
        if c_proc.returncode != 0:
            return {
                "compiled": False,
                "compile_rc": c_proc.returncode,
                "compile_stderr_tail": c_proc.stderr[-400:],
                "exit_code": None,
                "ubsan_triggered": False,
                "asan_triggered": False,
                "ub_free_run": False,
            }
        try:
            r_proc = subprocess.run(
                [str(exe_path)],
                cwd=cwd,
                capture_output=True,
                text=True,
                errors="replace",
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            return {
                "compiled": True,
                "compile_rc": 0,
                "exit_code": 124,
                "timed_out": True,
                "ubsan_triggered": False,
                "asan_triggered": False,
                "ub_free_run": False,
            }
        combined = r_proc.stdout + "\n" + r_proc.stderr
        ubsan = "runtime error:" in combined or "UndefinedBehaviorSanitizer" in combined
        asan = "AddressSanitizer" in combined or "ERROR: LeakSanitizer" in combined
        return {
            "compiled": True,
            "compile_rc": 0,
            "exit_code": r_proc.returncode,
            "timed_out": False,
            "ubsan_triggered": ubsan,
            "asan_triggered": asan,
            "ub_free_run": (r_proc.returncode == 0 and not ubsan and not asan),
            "stdout_tail": r_proc.stdout[-400:],
            "stderr_tail": r_proc.stderr[-400:],
        }


# ---------------------------------------------------------------------------
# Per-function CIL-native feature schema, callgraph prioritization,
# cost-aware & coverage-safe labeling, and JSON dataset export helpers.
# ---------------------------------------------------------------------------

CIL_FUNCTION_FEATURE_NAMES_V1: tuple[str, ...] = (
    "stmt_count",
    "cyclomatic_complexity",
    "loop_count",
    "max_loop_nesting_depth",
    "array_subscripts_1d",
    "array_subscripts_multid",
    "struct_union_copies",
    "ptr_arith_count",
    "ptr_deref_count",
    "ptr_density",
    "affine_iv_candidates",
    "bitwise_op_count",
    "bitwise_density",
    "float_op_count",
    "global_read_count",
    "global_write_count",
    "callgraph_fan_in",
    "callgraph_fan_out",
    "is_recursive",
    "has_indirect_call",
    "scalar_eq_assign_count",
    "relational_cond_count",
    "signed_int_op_count",
    "const_bounded_loops",
)

CIL_FUNCTION_FEATURE_NAMES_V2_EXTRAS: tuple[str, ...] = (
    "max_loop_stmt_count",
    "max_loop_inner_branches",
    "unbounded_loop_count",
    "branch_count",
    "post_merge_deref_branches",
    "callgraph_depth_from_entry",
    "callgraph_transitive_callees",
    "estimated_cost_score",
)

CIL_FUNCTION_FEATURE_NAMES: tuple[str, ...] = CIL_FUNCTION_FEATURE_NAMES_V1 + CIL_FUNCTION_FEATURE_NAMES_V2_EXTRAS

DATASET_SCHEMA_VERSION_V1 = "1.0"
DATASET_SCHEMA_VERSION = "2.0"

PARTITIONING_SLEVEL_BUCKETS: tuple[int, ...] = (0, 8, 16, 32)
PARTITIONING_UNROLL_BUCKETS: tuple[int, ...] = (0, 8, 16, 32)
LOOP_DISCHARGE_DOMAINS: frozenset[str] = frozenset({"gauges", "multidim"})

CORPUS_MANIFEST_PROJECT_IDS: frozenset[str] = frozenset(
    {
        "oscs_2048",
        "oscs_khash",
        "oscs_jsmn",
        "tweetnacl_crypto",
        "oscs_qlz",
        "oscs_genann",
        "musl_string",
        "oscs_libspng",
        "musl_math",
        "oscs_x509_parser",
        "oscs_miniz",
        "oscs_mini_gmp",
        "oscs_papabench",
        "oscs_libyaml",
        "mbedtls_core",
        "freertos_kernel",
        "oscs_chrony",
        "oscs_microstrain",
        "sqlite_core_50k",
    }
)

VERKER_PROJECT_ID = "verker_linux"

EXPANSION_PROJECT_IDS: frozenset[str] = frozenset(
    {
        VERKER_PROJECT_ID,
        "case_aes128",
        "case_sha3_kdf",
        "case_mlkem1024",
        "case_ecgdsa",
        "case_p384",
        "probe_bitwise_oracle",
        "probe_sign_oracle",
        "probe_taint_live",
    }
)


def compute_estimated_cost_score(features: Mapping[str, float]) -> float:
    """Deterministic static analysis cost proxy matching ``cil_features.ml`` (feature 31)."""
    stmt_count = float(features.get("stmt_count", 0.0))
    max_depth = float(features.get("max_loop_nesting_depth", 0.0))
    loop_count = float(features.get("loop_count", 0.0))
    cyc = float(features.get("cyclomatic_complexity", 0.0))
    return stmt_count * (1.0 + 0.5 * max_depth) + 10.0 * loop_count + 2.0 * cyc


def format_eva_domains_function_flag(
    assignments: Mapping[str, Sequence[str]],
    mode: str = "verified",
) -> str:
    """Format per-function domain assignments for Frama-C ``-eva-domains-function``.

    Frama-C 35 expects ``<domain>:<function>`` entries separated by commas.
    ``assignments`` maps ``function_name -> sequence of canonical domain keys``.
    """
    table = VERIFIED_DOMAIN_NAME if mode == "verified" else VANILLA_DOMAIN_NAME
    pairs: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for fn_name in sorted(assignments.keys()):
        fn = fn_name.strip()
        if not fn:
            continue
        canon = canonical_domain_subset(assignments[fn_name])
        for dom_key in canon:
            if dom_key == BASE_DOMAIN:
                continue
            dom_cli = table[dom_key]
            pair = (dom_cli, fn)
            if pair not in seen:
                seen.add(pair)
                pairs.append(pair)
    pairs.sort()
    return ",".join(f"{dom}:{fn}" for dom, fn in pairs)


def build_feature_dump_command(
    frama_c_base_cmd: Sequence[str],
    out_json_path: str | pathlib.Path,
    *,
    include_graph: bool = False,
) -> list[str]:
    """Append verified-heuristics feature-dump CLI flags to a Frama-C command."""
    cmd = [
        *frama_c_base_cmd,
        "-verified-heuristic-mode",
        "off",
        "-verified-heuristic-dump-features",
        str(out_json_path),
    ]
    if include_graph:
        cmd.append("-verified-heuristic-dump-graph")
    return cmd


def parse_eva_alarms_by_function(eva_stdout: str) -> dict[str, int]:
    """Estimate per-function alarm counts from Frama-C/Eva stdout logs.

    Tracks the active function context announced by ``[eva] computing for
    function <fn>`` / ``[eva] Recording results for <fn>`` and attributes
    ``[eva:alarm]`` lines accordingly.
    """
    counts: dict[str, int] = {}
    current_fn: str | None = None
    fn_enter_re = re.compile(r"\[eva\]\s+computing for function\s+([A-Za-z_][A-Za-z0-9_]*)")
    fn_done_re = re.compile(r"\[eva\]\s+Done for function\s+([A-Za-z_][A-Za-z0-9_]*)")
    alarm_re = re.compile(r"\[eva:alarm\]")
    stack: list[str] = []

    for line in eva_stdout.splitlines():
        m_enter = fn_enter_re.search(line)
        if m_enter:
            fn = m_enter.group(1)
            stack.append(fn)
            current_fn = fn
            continue
        m_done = fn_done_re.search(line)
        if m_done:
            fn = m_done.group(1)
            if stack and stack[-1] == fn:
                stack.pop()
            elif fn in stack:
                stack.remove(fn)
            current_fn = stack[-1] if stack else None
            continue
        if alarm_re.search(line) and current_fn is not None:
            counts[current_fn] = counts.get(current_fn, 0) + 1
    return counts


def prioritize_functions_for_labeling(
    feature_payload: Mapping[str, Any],
    baseline_alarms_by_func: Mapping[str, int],
    *,
    max_functions: int | None = None,
    max_callgraph_hops: int = 2,
) -> list[dict[str, Any]]:
    """Prioritize functions emitting baseline cvalue alarms or feeding alarmed callers.

    Uses the callgraph (``callees`` / ``callers``) exported by ``cil_features.ml``
    so per-function labeling focuses on alarmed functions (hop 0) and their
    direct/indirect callgraph neighbors up to ``max_callgraph_hops``.
    """
    raw_funcs = list(feature_payload.get("functions", ()))
    if not raw_funcs:
        return []

    by_name: dict[str, dict[str, Any]] = {}
    for fn in raw_funcs:
        name = str(fn.get("name", "")).strip()
        if name:
            by_name[name] = dict(fn)

    alarmed_seeds = [name for name in by_name if int(baseline_alarms_by_func.get(name, 0)) > 0]
    hop_dist: dict[str, int] = {}

    if alarmed_seeds:
        q: deque[tuple[str, int]] = deque()
        for seed in sorted(alarmed_seeds):
            hop_dist[seed] = 0
            q.append((seed, 0))
        while q:
            cur, dist = q.popleft()
            if dist >= max_callgraph_hops:
                continue
            node = by_name[cur]
            neighbors = list(node.get("callees", ())) + list(node.get("callers", ()))
            for nb in sorted(set(neighbors)):
                if nb in by_name and nb not in hop_dist:
                    hop_dist[nb] = dist + 1
                    q.append((nb, dist + 1))
        eligible = [name for name in by_name if name in hop_dist]
    else:
        eligible = list(by_name.keys())
        for name in eligible:
            hop_dist[name] = 0

    def _stmt_count(name: str) -> float:
        feats = by_name[name].get("features", {})
        return float(feats.get("stmt_count", 0.0))

    eligible.sort(
        key=lambda n: (
            0 if int(baseline_alarms_by_func.get(n, 0)) > 0 else 1,
            hop_dist.get(n, max_callgraph_hops + 1),
            -int(baseline_alarms_by_func.get(n, 0)),
            -_stmt_count(n),
            n,
        )
    )
    if max_functions is not None and max_functions >= 0:
        eligible = eligible[:max_functions]

    prioritized: list[dict[str, Any]] = []
    for name in eligible:
        entry = dict(by_name[name])
        entry["baseline_alarms"] = int(baseline_alarms_by_func.get(name, 0))
        entry["callgraph_hop"] = hop_dist.get(name, -1)
        prioritized.append(entry)
    return prioritized


@dataclass(frozen=True)
class PartitioningAction:
    """Discrete per-function partitioning action (slevel, loop-unroll, split)."""

    slevel_bucket: int = 0
    unroll_bucket: int = 0
    split_enabled: int = 0

    def __post_init__(self) -> None:
        if not (0 <= self.slevel_bucket < len(PARTITIONING_SLEVEL_BUCKETS)):
            raise ValueError(
                f"slevel_bucket must be in 0..{len(PARTITIONING_SLEVEL_BUCKETS) - 1}, got {self.slevel_bucket}"
            )
        if not (0 <= self.unroll_bucket < len(PARTITIONING_UNROLL_BUCKETS)):
            raise ValueError(
                f"unroll_bucket must be in 0..{len(PARTITIONING_UNROLL_BUCKETS) - 1}, got {self.unroll_bucket}"
            )
        if self.split_enabled not in (0, 1):
            raise ValueError(f"split_enabled must be 0 or 1, got {self.split_enabled}")

    @property
    def slevel_value(self) -> int:
        return PARTITIONING_SLEVEL_BUCKETS[self.slevel_bucket]

    @property
    def unroll_value(self) -> int:
        return PARTITIONING_UNROLL_BUCKETS[self.unroll_bucket]

    def to_dict(self) -> dict[str, int]:
        return {
            "slevel_bucket": self.slevel_bucket,
            "unroll_bucket": self.unroll_bucket,
            "split_enabled": self.split_enabled,
            "slevel_value": self.slevel_value,
            "unroll_value": self.unroll_value,
        }


@dataclass(frozen=True)
class FunctionPartitioningLabel:
    """Joint domain-conditioned per-function partitioning label outcome.

    ``partitioning_alarm_delta`` and ``partitioning_wall_delta_s`` follow the
    repository convention ``final - baseline`` (negative alarm delta denotes
    alarm reduction; positive wall delta denotes additional runtime).
    """

    slevel_bucket: int = 0
    unroll_bucket: int = 0
    split_enabled: int = 0
    conditioned_on_domains: tuple[str, ...] = ()
    partitioning_alarm_delta: int = 0
    partitioning_wall_delta_s: float = 0.0
    coverage_guarded_actions: tuple[dict[str, int], ...] = ()
    oracle_verified_actions: tuple[dict[str, int], ...] = ()
    redundant_unroll_suppressed: bool = False
    steps: tuple[dict[str, Any], ...] = ()

    @property
    def action(self) -> PartitioningAction:
        return PartitioningAction(
            slevel_bucket=self.slevel_bucket,
            unroll_bucket=self.unroll_bucket,
            split_enabled=self.split_enabled,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "slevel_bucket": self.slevel_bucket,
            "unroll_bucket": self.unroll_bucket,
            "split_enabled": self.split_enabled,
            "conditioned_on_domains": list(self.conditioned_on_domains),
            "partitioning_alarm_delta": self.partitioning_alarm_delta,
            "partitioning_wall_delta_s": round(self.partitioning_wall_delta_s, 4),
        }


@dataclass(frozen=True)
class FunctionDomainLabel:
    """Cost-aware & coverage-safe per-function domain and partitioning labeling result."""

    target_id: str
    project_id: str
    function_name: str
    selected_domains: tuple[str, ...]
    domain_labels: dict[str, int]
    baseline_alarms: int
    final_alarms: int
    baseline_wall_s: float
    final_wall_s: float
    callgraph_hop: int
    coverage_guarded_domains: tuple[str, ...] = ()
    oracle_verified_domains: tuple[str, ...] = ()
    steps: tuple[dict[str, Any], ...] = ()
    partitioning_label: FunctionPartitioningLabel | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "target_id": self.target_id,
            "project_id": self.project_id,
            "function_name": self.function_name,
            "selected_domains": list(self.selected_domains),
            "domain_labels": dict(self.domain_labels),
            "baseline_alarms": self.baseline_alarms,
            "final_alarms": self.final_alarms,
            "baseline_wall_s": round(self.baseline_wall_s, 4),
            "final_wall_s": round(self.final_wall_s, 4),
            "callgraph_hop": self.callgraph_hop,
            "coverage_guarded_domains": list(self.coverage_guarded_domains),
            "oracle_verified_domains": list(self.oracle_verified_domains),
            "steps": list(self.steps),
        }
        if self.partitioning_label is not None:
            out["partitioning_labels"] = self.partitioning_label.to_dict()
        return out


@dataclass(frozen=True)
class PerFunctionLabelingResult:
    """Aggregate per-function labeling output for one corpus target."""

    target_id: str
    project_id: str
    baseline_record: DomainEvalRecord
    final_record: DomainEvalRecord
    selected_assignments: dict[str, tuple[str, ...]]
    function_labels: tuple[FunctionDomainLabel, ...]
    anomalies: tuple[DomainAnomaly, ...]
    eva_domains_function_flag: str
    selected_partitioning: dict[str, PartitioningAction] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "target_id": self.target_id,
            "project_id": self.project_id,
            "baseline_record": self.baseline_record.to_dict(),
            "final_record": self.final_record.to_dict(),
            "selected_assignments": {k: list(v) for k, v in sorted(self.selected_assignments.items())},
            "selected_partitioning": {k: v.to_dict() for k, v in sorted(self.selected_partitioning.items())},
            "function_labels": [fl.to_dict() for fl in self.function_labels],
            "anomalies": [a.to_dict() for a in self.anomalies],
            "eva_domains_function_flag": self.eva_domains_function_flag,
        }


PerFunctionEvalFn = Callable[[Mapping[str, tuple[str, ...]]], DomainEvalRecord]
PartitioningEvalFn = Callable[[str, PartitioningAction], DomainEvalRecord]
TargetPartitioningEvalFn = Callable[[Mapping[str, tuple[str, ...]], Mapping[str, PartitioningAction]], DomainEvalRecord]
ConcreteOracleFn = Callable[[], dict[str, Any]]


def should_accept_domain_activation(
    baseline: DomainEvalRecord,
    current_best: DomainEvalRecord,
    trial: DomainEvalRecord,
    *,
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    min_alarms_per_second: float = 0.0,
    guard_coverage: bool = True,
    concrete_oracle_fn: ConcreteOracleFn | None = None,
) -> tuple[bool, str, bool]:
    """Evaluate Section 3.1 cost-aware & coverage-safe acceptance criterion.

    Returns ``(accepted, reason, oracle_verified)``.
    Accepts ``trial`` only when:
      1. ``trial.succeeded`` (``exit_code == 0`` and not ``timed_out``),
      2. ``max_wall_s`` is respected,
      3. ``is_coverage_drop_with_alarm_drop(baseline, trial)`` is False (or
         explicitly confirmed as UB-free dead-path pruning by ``concrete_oracle_fn``),
      4. ``alarms_total`` decreases and meets ``cost_weight`` or
         ``min_alarms_per_second`` (``delta_alarms / max(delta_t, 0.01) >= tau``).
    """
    if not trial.succeeded:
        return (False, "trial_failed_or_timed_out", False)
    if max_wall_s is not None and trial.wall_s > max_wall_s:
        return (False, "exceeded_wall_budget", False)

    oracle_verified = False
    if guard_coverage and is_coverage_drop_with_alarm_drop(baseline, trial):
        if concrete_oracle_fn is not None:
            oracle_res = concrete_oracle_fn()
            if bool(oracle_res.get("ub_free_run")) and bool(oracle_res.get("dead_path_confirmed")):
                oracle_verified = True
            else:
                return (False, "blocked_by_coverage_drop_guard_oracle_unconfirmed", False)
        else:
            return (False, "blocked_by_coverage_drop_guard", False)

    alarm_gain = current_best.alarms_total - trial.alarms_total
    if alarm_gain <= 0:
        return (False, "no_alarm_reduction", oracle_verified)

    delta_t = max(trial.wall_s - current_best.wall_s, 0.01)
    gain_rate = alarm_gain / delta_t

    cur_obj = current_best.alarms_total + cost_weight * current_best.wall_s
    trial_obj = trial.alarms_total + cost_weight * trial.wall_s
    obj_improves = trial_obj < cur_obj
    rate_meets = gain_rate >= min_alarms_per_second

    if cost_weight > 0.0 and min_alarms_per_second > 0.0:
        if obj_improves or rate_meets:
            reason = "accepted_oracle_verified_cost_gain" if oracle_verified else "accepted_cost_or_rate_gain"
            return (True, reason, oracle_verified)
        return (False, "below_cost_and_rate_threshold", oracle_verified)
    if cost_weight > 0.0:
        if obj_improves:
            reason = "accepted_oracle_verified_cost_gain" if oracle_verified else "accepted_cost_weight_gain"
            return (True, reason, oracle_verified)
        return (False, "below_cost_weight_objective", oracle_verified)
    if min_alarms_per_second > 0.0:
        if rate_meets:
            reason = "accepted_oracle_verified_rate_gain" if oracle_verified else "accepted_rate_threshold"
            return (True, reason, oracle_verified)
        return (False, "below_min_alarms_per_second", oracle_verified)

    reason = "accepted_oracle_verified_alarm_drop" if oracle_verified else "accepted_alarm_drop"
    return (True, reason, oracle_verified)


def format_eva_partitioning_flags(
    slevel_by_func: Mapping[str, int] | None = None,
    *,
    auto_loop_unroll: int | None = None,
    split_return_auto: bool = False,
) -> list[str]:
    """Format Frama-C Eva partitioning CLI flags for offline probe runs."""
    flags: list[str] = []
    if slevel_by_func:
        entries = sorted((fn.strip(), int(val)) for fn, val in slevel_by_func.items() if fn.strip() and int(val) > 0)
        if entries:
            flags.extend(["-eva-slevel-function", ",".join(f"{fn}:{val}" for fn, val in entries)])
    if auto_loop_unroll is not None and int(auto_loop_unroll) > 0:
        flags.extend(["-eva-auto-loop-unroll", str(int(auto_loop_unroll))])
    if split_return_auto:
        flags.extend(["-eva-split-return", "auto"])
    return flags


def build_partitioning_probe_configs(
    selected_domains: Sequence[str],
    fn_features: Mapping[str, float] | None = None,
    *,
    max_slevel_bucket: int = 3,
    max_unroll_bucket: int = 3,
    allow_split: bool = True,
    loop_alarms_discharged_by_domains: bool = False,
) -> list[PartitioningAction]:
    """Build ordered candidate partitioning actions conditioned on selected domains.

    Avoids proposing large loop-unroll buckets (16/32) when ``gauges`` or
    ``multidim`` is already active and loop alarms were discharged (or no
    unbounded loops remain), and caps aggressive ``slevel`` under ``multidim``.
    """
    canon_doms = tuple(d for d in canonical_domain_subset(selected_domains) if d != BASE_DOMAIN)
    dom_set = set(canon_doms)
    has_loop_domain = bool(dom_set & LOOP_DISCHARGE_DOMAINS)
    has_multidim = "multidim" in dom_set

    s_cap = max(0, min(int(max_slevel_bucket), len(PARTITIONING_SLEVEL_BUCKETS) - 1))
    u_cap = max(0, min(int(max_unroll_bucket), len(PARTITIONING_UNROLL_BUCKETS) - 1))

    if has_multidim:
        s_cap = min(s_cap, 1)

    suppress_large_unroll = False
    if has_loop_domain:
        if loop_alarms_discharged_by_domains:
            suppress_large_unroll = True
        elif fn_features is not None and float(fn_features.get("unbounded_loop_count", 0.0)) <= 0.0:
            suppress_large_unroll = True
    if suppress_large_unroll:
        u_cap = min(u_cap, 1)

    can_split = allow_split
    if can_split and fn_features is not None:
        br_cnt = float(fn_features.get("branch_count", 0.0))
        pm_cnt = float(fn_features.get("post_merge_deref_branches", 0.0))
        cyc = float(fn_features.get("cyclomatic_complexity", 0.0))
        if br_cnt <= 0.0 and pm_cnt <= 0.0 and cyc <= 1.0:
            can_split = False

    configs: list[PartitioningAction] = [PartitioningAction(0, 0, 0)]
    seen: set[PartitioningAction] = {configs[0]}

    def _add(action: PartitioningAction) -> None:
        if action not in seen:
            seen.add(action)
            configs.append(action)

    for sb in range(1, s_cap + 1):
        _add(PartitioningAction(slevel_bucket=sb, unroll_bucket=0, split_enabled=0))

    if not (has_loop_domain and loop_alarms_discharged_by_domains):
        for ub in range(1, u_cap + 1):
            _add(PartitioningAction(slevel_bucket=0, unroll_bucket=ub, split_enabled=0))

    if can_split:
        _add(PartitioningAction(slevel_bucket=0, unroll_bucket=0, split_enabled=1))

    # Joint combinations of moderate slevel + unroll + split.
    if not (has_loop_domain and loop_alarms_discharged_by_domains):
        for sb in range(1, min(s_cap, 2) + 1):
            for ub in range(1, min(u_cap, 2) + 1):
                _add(PartitioningAction(slevel_bucket=sb, unroll_bucket=ub, split_enabled=0))
                if can_split and sb == 1 and ub == 1:
                    _add(PartitioningAction(slevel_bucket=sb, unroll_bucket=ub, split_enabled=1))
    if can_split and s_cap >= 1:
        _add(PartitioningAction(slevel_bucket=1, unroll_bucket=0, split_enabled=1))

    return configs


def should_accept_partitioning_action(
    baseline: DomainEvalRecord,
    current_best: DomainEvalRecord,
    trial: DomainEvalRecord,
    *,
    action: PartitioningAction,
    current_action: PartitioningAction = PartitioningAction(0, 0, 0),
    conditioned_on_domains: Sequence[str] = (),
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    min_alarms_per_second: float = 0.0,
    guard_coverage: bool = True,
    concrete_oracle_fn: ConcreteOracleFn | None = None,
) -> tuple[bool, str, bool]:
    """Evaluate cost-aware, coverage-safe acceptance for a partitioning action.

    Returns ``(accepted, reason, oracle_verified)``.
    Enforces:
      1. ``trial.succeeded`` (``exit_code == 0`` and not ``timed_out``),
      2. ``trial.wall_s <= max_wall_s`` when budgeted,
      3. ``is_coverage_drop_with_alarm_drop(baseline, trial)`` is False (unless
         confirmed as UB-free dead-path pruning by ``concrete_oracle_fn``),
      4. Redundant large loop-unrolling suppression when ``gauges`` or
         ``multidim`` is already active and no further alarm reduction occurs,
      5. Strict alarm reduction relative to ``baseline`` and improved
         ``alarms_total + cost_weight * wall_s`` objective (or strictly lower
         wall time at equal alarm reduction).
    """
    if not trial.succeeded:
        return (False, "trial_failed_or_timed_out", False)
    if max_wall_s is not None and trial.wall_s > max_wall_s:
        return (False, "exceeded_wall_budget", False)

    canon_doms = set(d for d in canonical_domain_subset(conditioned_on_domains) if d != BASE_DOMAIN)
    has_loop_domain = bool(canon_doms & LOOP_DISCHARGE_DOMAINS)

    oracle_verified = False
    if guard_coverage and is_coverage_drop_with_alarm_drop(baseline, trial):
        if concrete_oracle_fn is not None:
            oracle_res = concrete_oracle_fn()
            if bool(oracle_res.get("ub_free_run")) and bool(oracle_res.get("dead_path_confirmed")):
                oracle_verified = True
            else:
                return (False, "blocked_by_coverage_drop_guard_oracle_unconfirmed", False)
        else:
            return (False, "blocked_by_coverage_drop_guard", False)

    # Suppress redundant large loop unrolling when gauges/multidim already covers loops.
    if (
        has_loop_domain
        and action.unroll_bucket >= 2
        and action.unroll_bucket > current_action.unroll_bucket
        and trial.alarms_total >= current_best.alarms_total
    ):
        return (False, "suppressed_redundant_unroll_with_loop_domain", oracle_verified)

    if trial.alarms_total >= baseline.alarms_total:
        if has_loop_domain and action.unroll_bucket > current_action.unroll_bucket:
            return (False, "suppressed_redundant_unroll_with_loop_domain", oracle_verified)
        return (False, "no_alarm_reduction_vs_baseline", oracle_verified)

    alarm_gain = current_best.alarms_total - trial.alarms_total
    cur_obj = current_best.alarms_total + cost_weight * current_best.wall_s
    trial_obj = trial.alarms_total + cost_weight * trial.wall_s

    if alarm_gain == 0:
        if trial.wall_s + 1e-6 < current_best.wall_s and (cost_weight <= 0.0 or trial_obj < cur_obj):
            reason = (
                "accepted_oracle_verified_faster_tie" if oracle_verified else "accepted_faster_same_alarm_reduction"
            )
            return (True, reason, oracle_verified)
        if has_loop_domain and action.unroll_bucket > current_action.unroll_bucket:
            return (False, "suppressed_redundant_unroll_with_loop_domain", oracle_verified)
        return (False, "no_further_alarm_reduction", oracle_verified)

    if alarm_gain < 0:
        return (False, "alarm_regression_vs_current_best", oracle_verified)

    delta_t = max(trial.wall_s - current_best.wall_s, 0.01)
    gain_rate = alarm_gain / delta_t
    obj_improves = trial_obj < cur_obj
    rate_meets = gain_rate >= min_alarms_per_second

    if cost_weight > 0.0 and min_alarms_per_second > 0.0:
        if obj_improves and rate_meets:
            reason = "accepted_oracle_verified_cost_gain" if oracle_verified else "accepted_cost_and_rate_gain"
            return (True, reason, oracle_verified)
        return (False, "below_cost_or_rate_threshold", oracle_verified)
    if cost_weight > 0.0:
        if obj_improves:
            reason = "accepted_oracle_verified_cost_gain" if oracle_verified else "accepted_cost_weight_gain"
            return (True, reason, oracle_verified)
        return (False, "below_cost_weight_objective", oracle_verified)
    if min_alarms_per_second > 0.0:
        if rate_meets:
            reason = "accepted_oracle_verified_rate_gain" if oracle_verified else "accepted_rate_threshold"
            return (True, reason, oracle_verified)
        return (False, "below_min_alarms_per_second", oracle_verified)

    reason = "accepted_oracle_verified_alarm_drop" if oracle_verified else "accepted_alarm_drop"
    return (True, reason, oracle_verified)


def select_partitioning_action(
    baseline_record: DomainEvalRecord,
    candidate_evals: Sequence[tuple[PartitioningAction, DomainEvalRecord]],
    *,
    conditioned_on_domains: Sequence[str] = (),
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    min_alarms_per_second: float = 0.0,
    guard_coverage: bool = True,
    concrete_oracle_fn: ConcreteOracleFn | None = None,
) -> FunctionPartitioningLabel:
    """Select the optimal cost-aware, coverage-safe partitioning action from measured trials."""
    canon_doms = tuple(d for d in canonical_domain_subset(conditioned_on_domains) if d != BASE_DOMAIN)
    best_action = PartitioningAction(0, 0, 0)
    best_rec = baseline_record
    steps: list[dict[str, Any]] = []
    guarded_actions: list[dict[str, int]] = []
    oracle_actions: list[dict[str, int]] = []
    redundant_suppressed = False

    # Evaluate in increasing aggressiveness so smaller buckets win ties cleanly.
    ordered = sorted(
        candidate_evals,
        key=lambda item: (
            item[0].unroll_bucket,
            item[0].slevel_bucket,
            item[0].split_enabled,
        ),
    )

    for action, trial_rec in ordered:
        if action == PartitioningAction(0, 0, 0):
            continue
        accepted, reason, oracle_ok = should_accept_partitioning_action(
            baseline_record,
            best_rec,
            trial_rec,
            action=action,
            current_action=best_action,
            conditioned_on_domains=canon_doms,
            max_wall_s=max_wall_s,
            cost_weight=cost_weight,
            min_alarms_per_second=min_alarms_per_second,
            guard_coverage=guard_coverage,
            concrete_oracle_fn=concrete_oracle_fn,
        )
        if reason.startswith("blocked_by_coverage_drop_guard"):
            guarded_actions.append(action.to_dict())
        if reason == "suppressed_redundant_unroll_with_loop_domain":
            redundant_suppressed = True
        if accepted and oracle_ok:
            oracle_actions.append(action.to_dict())

        steps.append(
            {
                "action": action.to_dict(),
                "accepted": accepted,
                "reason": reason,
                "trial_succeeded": trial_rec.succeeded,
                "trial_alarms": trial_rec.alarms_total,
                "trial_wall_s": round(trial_rec.wall_s, 4),
                "best_alarms_before": best_rec.alarms_total,
                "best_wall_s_before": round(best_rec.wall_s, 4),
                "oracle_verified": oracle_ok,
            }
        )
        if accepted:
            best_action = action
            best_rec = trial_rec

    return FunctionPartitioningLabel(
        slevel_bucket=best_action.slevel_bucket,
        unroll_bucket=best_action.unroll_bucket,
        split_enabled=best_action.split_enabled,
        conditioned_on_domains=canon_doms,
        partitioning_alarm_delta=best_rec.alarms_total - baseline_record.alarms_total,
        partitioning_wall_delta_s=best_rec.wall_s - baseline_record.wall_s,
        coverage_guarded_actions=tuple(guarded_actions),
        oracle_verified_actions=tuple(oracle_actions),
        redundant_unroll_suppressed=redundant_suppressed,
        steps=tuple(steps),
    )


def label_function_partitioning(
    function_name: str,
    selected_domains: Sequence[str],
    baseline_record: DomainEvalRecord,
    eval_partitioning_fn: PartitioningEvalFn,
    *,
    fn_features: Mapping[str, float] | None = None,
    max_slevel_bucket: int = 3,
    max_unroll_bucket: int = 3,
    allow_split: bool = True,
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    min_alarms_per_second: float = 0.0,
    guard_coverage: bool = True,
    concrete_oracle_fn: ConcreteOracleFn | None = None,
) -> FunctionPartitioningLabel:
    """Run staged domain-conditioned partitioning labeling for one function.

    Stages (conditioned on ``selected_domains``):
      1. ``slevel_bucket`` in ``1..max_slevel_bucket`` (stops escalating on
         timeout/failure/budget/guard).
      2. ``unroll_bucket`` in ``1..max_unroll_bucket`` on top of best ``slevel``;
         suppresses redundant large unrolling (``unroll_bucket >= 2``) when
         ``gauges`` or ``multidim`` already discharges loop alarms without
         further reduction.
      3. ``split_enabled = 1`` on top of ``(best_slevel, best_unroll)``.
    """
    canon_doms = tuple(d for d in canonical_domain_subset(selected_domains) if d != BASE_DOMAIN)
    has_loop_domain = bool(set(canon_doms) & LOOP_DISCHARGE_DOMAINS)

    cache: dict[PartitioningAction, DomainEvalRecord] = {PartitioningAction(0, 0, 0): baseline_record}

    def _eval(action: PartitioningAction) -> DomainEvalRecord:
        if action not in cache:
            cache[action] = eval_partitioning_fn(function_name, action)
        return cache[action]

    best_action = PartitioningAction(0, 0, 0)
    best_rec = baseline_record
    steps: list[dict[str, Any]] = []
    guarded_actions: list[dict[str, int]] = []
    oracle_actions: list[dict[str, int]] = []
    redundant_suppressed = False

    def _try(stage: str, action: PartitioningAction) -> tuple[bool, str, DomainEvalRecord]:
        nonlocal best_action, best_rec, redundant_suppressed
        trial_rec = _eval(action)
        accepted, reason, oracle_ok = should_accept_partitioning_action(
            baseline_record,
            best_rec,
            trial_rec,
            action=action,
            current_action=best_action,
            conditioned_on_domains=canon_doms,
            max_wall_s=max_wall_s,
            cost_weight=cost_weight,
            min_alarms_per_second=min_alarms_per_second,
            guard_coverage=guard_coverage,
            concrete_oracle_fn=concrete_oracle_fn,
        )
        if reason.startswith("blocked_by_coverage_drop_guard"):
            guarded_actions.append(action.to_dict())
        if reason == "suppressed_redundant_unroll_with_loop_domain":
            redundant_suppressed = True
        if accepted and oracle_ok:
            oracle_actions.append(action.to_dict())

        steps.append(
            {
                "stage": stage,
                "function": function_name,
                "action": action.to_dict(),
                "accepted": accepted,
                "reason": reason,
                "trial_succeeded": trial_rec.succeeded,
                "trial_alarms": trial_rec.alarms_total,
                "trial_wall_s": round(trial_rec.wall_s, 4),
                "best_alarms_before": best_rec.alarms_total,
                "best_wall_s_before": round(best_rec.wall_s, 4),
                "oracle_verified": oracle_ok,
            }
        )
        if accepted:
            best_action = action
            best_rec = trial_rec
        return accepted, reason, trial_rec

    s_cap = max(0, min(int(max_slevel_bucket), len(PARTITIONING_SLEVEL_BUCKETS) - 1))
    u_cap = max(0, min(int(max_unroll_bucket), len(PARTITIONING_UNROLL_BUCKETS) - 1))

    # Stage 1: slevel bucket sweep
    for sb in range(1, s_cap + 1):
        action = PartitioningAction(slevel_bucket=sb, unroll_bucket=0, split_enabled=0)
        accepted, reason, trial_rec = _try("slevel", action)
        if not trial_rec.succeeded or reason in ("exceeded_wall_budget", "blocked_by_coverage_drop_guard"):
            break
        if accepted and best_rec.alarms_total == 0:
            break

    # Stage 2: loop unroll bucket sweep (conditioned on gauges/multidim)
    if has_loop_domain and best_rec.alarms_total == 0:
        redundant_suppressed = True
        steps.append(
            {
                "stage": "unroll",
                "function": function_name,
                "action": PartitioningAction(best_action.slevel_bucket, 1, 0).to_dict(),
                "accepted": False,
                "reason": "suppressed_redundant_unroll_with_loop_domain",
            }
        )
    else:
        for ub in range(1, u_cap + 1):
            action = PartitioningAction(
                slevel_bucket=best_action.slevel_bucket,
                unroll_bucket=ub,
                split_enabled=0,
            )
            accepted, reason, trial_rec = _try("unroll", action)
            if not trial_rec.succeeded or reason in ("exceeded_wall_budget", "blocked_by_coverage_drop_guard"):
                break
            if has_loop_domain and not accepted:
                redundant_suppressed = True
                break
            if accepted and best_rec.alarms_total == 0:
                break

    # Stage 3: conditional split toggle
    can_split = allow_split
    if can_split and fn_features is not None:
        br_cnt = float(fn_features.get("branch_count", 0.0))
        pm_cnt = float(fn_features.get("post_merge_deref_branches", 0.0))
        cyc = float(fn_features.get("cyclomatic_complexity", 0.0))
        if br_cnt <= 0.0 and pm_cnt <= 0.0 and cyc <= 1.0:
            can_split = False
    if can_split and best_rec.alarms_total > 0:
        split_action = PartitioningAction(
            slevel_bucket=best_action.slevel_bucket,
            unroll_bucket=best_action.unroll_bucket,
            split_enabled=1,
        )
        _try("split", split_action)

    return FunctionPartitioningLabel(
        slevel_bucket=best_action.slevel_bucket,
        unroll_bucket=best_action.unroll_bucket,
        split_enabled=best_action.split_enabled,
        conditioned_on_domains=canon_doms,
        partitioning_alarm_delta=best_rec.alarms_total - baseline_record.alarms_total,
        partitioning_wall_delta_s=best_rec.wall_s - baseline_record.wall_s,
        coverage_guarded_actions=tuple(guarded_actions),
        oracle_verified_actions=tuple(oracle_actions),
        redundant_unroll_suppressed=redundant_suppressed,
        steps=tuple(steps),
    )


def label_target_per_function(
    target_id: str,
    project_id: str,
    feature_payload: Mapping[str, Any],
    baseline_alarms_by_func: Mapping[str, int],
    eval_assignment_fn: PerFunctionEvalFn,
    *,
    candidates: Sequence[str] = CANDIDATE_DOMAINS,
    mode: str = "verified",
    max_wall_s: float | None = None,
    cost_weight: float = 0.0,
    min_alarms_per_second: float = 0.0,
    guard_coverage: bool = True,
    max_functions: int | None = None,
    max_callgraph_hops: int = 2,
    max_domains_per_fn: int = 4,
    concrete_oracle_fn: ConcreteOracleFn | None = None,
    eval_partitioning_fn: TargetPartitioningEvalFn | None = None,
    max_slevel_bucket: int = 3,
    max_unroll_bucket: int = 3,
    allow_split: bool = True,
) -> PerFunctionLabelingResult:
    """Run cost-aware & coverage-safe per-function domain (and optional joint partitioning) labeling."""
    ordered_cands = [d for d in candidates if d != BASE_DOMAIN]
    for d in ordered_cands:
        if d not in VANILLA_DOMAIN_NAME:
            raise ValueError(f"Unknown Eva domain key: {d}")

    prioritized = prioritize_functions_for_labeling(
        feature_payload,
        baseline_alarms_by_func,
        max_functions=max_functions,
        max_callgraph_hops=max_callgraph_hops,
    )

    assignments: dict[str, tuple[str, ...]] = {}
    partitioning_by_fn: dict[str, PartitioningAction] = {}
    baseline_rec = eval_assignment_fn({})
    current_best = baseline_rec
    all_evals: list[DomainEvalRecord] = [baseline_rec]
    fn_labels: list[FunctionDomainLabel] = []

    for fn_entry in prioritized:
        fn_name = str(fn_entry["name"])
        fn_feats = fn_entry.get("features", {})
        is_rec = float(fn_feats.get("is_recursive", 0.0)) >= 0.5
        fn_start_rec = current_best
        accepted_for_fn: list[str] = []
        guarded_for_fn: list[str] = []
        oracle_for_fn: list[str] = []
        steps: list[dict[str, Any]] = []

        for cand in ordered_cands:
            if len(accepted_for_fn) >= max_domains_per_fn:
                break
            if cand == "multidim" and is_rec:
                steps.append(
                    {
                        "function": fn_name,
                        "candidate": cand,
                        "accepted": False,
                        "reason": "skipped_recursive_multidim_gate",
                    }
                )
                continue

            trial_fn_doms = tuple([*accepted_for_fn, cand])
            trial_assign = dict(assignments)
            trial_assign[fn_name] = trial_fn_doms
            trial_rec = (
                eval_partitioning_fn(trial_assign, partitioning_by_fn)
                if eval_partitioning_fn is not None and partitioning_by_fn
                else eval_assignment_fn(trial_assign)
            )
            all_evals.append(trial_rec)

            accepted, reason, oracle_ok = should_accept_domain_activation(
                baseline_rec,
                current_best,
                trial_rec,
                max_wall_s=max_wall_s,
                cost_weight=cost_weight,
                min_alarms_per_second=min_alarms_per_second,
                guard_coverage=guard_coverage,
                concrete_oracle_fn=concrete_oracle_fn,
            )
            if reason.startswith("blocked_by_coverage_drop_guard"):
                guarded_for_fn.append(cand)
            if accepted and oracle_ok:
                oracle_for_fn.append(cand)

            steps.append(
                {
                    "function": fn_name,
                    "candidate": cand,
                    "accepted": accepted,
                    "reason": reason,
                    "trial_succeeded": trial_rec.succeeded,
                    "trial_alarms": trial_rec.alarms_total,
                    "trial_wall_s": round(trial_rec.wall_s, 4),
                    "best_alarms_before": current_best.alarms_total,
                    "best_wall_s_before": round(current_best.wall_s, 4),
                    "oracle_verified": oracle_ok,
                }
            )
            if accepted:
                accepted_for_fn.append(cand)
                assignments[fn_name] = tuple(accepted_for_fn)
                current_best = trial_rec

        part_label: FunctionPartitioningLabel | None = None
        if eval_partitioning_fn is not None:
            part_base_rec = current_best

            def _eval_part(f_name: str, act: PartitioningAction) -> DomainEvalRecord:
                trial_part = dict(partitioning_by_fn)
                trial_part[f_name] = act
                rec = eval_partitioning_fn(assignments, trial_part)
                all_evals.append(rec)
                return rec

            part_label = label_function_partitioning(
                fn_name,
                tuple(accepted_for_fn),
                part_base_rec,
                _eval_part,
                fn_features=fn_feats,
                max_slevel_bucket=max_slevel_bucket,
                max_unroll_bucket=max_unroll_bucket,
                allow_split=allow_split,
                max_wall_s=max_wall_s,
                cost_weight=cost_weight,
                min_alarms_per_second=min_alarms_per_second,
                guard_coverage=guard_coverage,
                concrete_oracle_fn=concrete_oracle_fn,
            )
            chosen_act = part_label.action
            if chosen_act != PartitioningAction(0, 0, 0):
                partitioning_by_fn[fn_name] = chosen_act
                current_best = eval_partitioning_fn(assignments, partitioning_by_fn)

        dom_label_map = {d: (1 if d in accepted_for_fn else 0) for d in CANDIDATE_DOMAINS}
        fn_labels.append(
            FunctionDomainLabel(
                target_id=target_id,
                project_id=project_id,
                function_name=fn_name,
                selected_domains=tuple(accepted_for_fn),
                domain_labels=dom_label_map,
                baseline_alarms=fn_start_rec.alarms_total,
                final_alarms=current_best.alarms_total,
                baseline_wall_s=fn_start_rec.wall_s,
                final_wall_s=current_best.wall_s,
                callgraph_hop=int(fn_entry.get("callgraph_hop", -1)),
                coverage_guarded_domains=tuple(guarded_for_fn),
                oracle_verified_domains=tuple(oracle_for_fn),
                steps=tuple(steps),
                partitioning_label=part_label,
            )
        )

    anomalies = analyze_domain_sweep_anomalies(baseline_rec, all_evals)
    cli_flag = format_eva_domains_function_flag(assignments, mode=mode)
    return PerFunctionLabelingResult(
        target_id=target_id,
        project_id=project_id,
        baseline_record=baseline_rec,
        final_record=current_best,
        selected_assignments=assignments,
        function_labels=tuple(fn_labels),
        anomalies=anomalies,
        eva_domains_function_flag=cli_flag,
        selected_partitioning=partitioning_by_fn,
    )


def _extract_v2_feature_vector(feat_entry: Mapping[str, Any]) -> list[float]:
    """Extract canonical 32-element feature vector with deterministic v1 fallbacks."""
    raw_feats = feat_entry.get("features", {})
    loops = list(feat_entry.get("loops", ()))
    branches = list(feat_entry.get("branches", ()))
    derived: dict[str, float] = {
        "max_loop_stmt_count": float(max((int(lp.get("stmt_count", 0)) for lp in loops), default=0)),
        "max_loop_inner_branches": float(max((int(lp.get("inner_branch_count", 0)) for lp in loops), default=0)),
        "unbounded_loop_count": float(sum(1 for lp in loops if not bool(lp.get("static_bound_detectable", False)))),
        "branch_count": float(len(branches)),
        "post_merge_deref_branches": float(sum(1 for br in branches if int(br.get("post_merge_derefs", 0)) >= 2)),
        "callgraph_depth_from_entry": 0.0,
        "callgraph_transitive_callees": float(len(feat_entry.get("callees", ()))),
        "estimated_cost_score": compute_estimated_cost_score(raw_feats),
    }
    vec: list[float] = []
    for name in CIL_FUNCTION_FEATURE_NAMES:
        if name in raw_feats:
            vec.append(float(raw_feats[name]))
        else:
            vec.append(float(derived.get(name, 0.0)))
    return vec


def build_training_dataset(
    feature_payloads_by_target: Mapping[str, Mapping[str, Any]],
    labeling_results_by_target: Mapping[str, PerFunctionLabelingResult],
) -> dict[str, Any]:
    """Join OCaml-dumped CIL feature vectors with per-function domain + partitioning labels.

    Produces a deterministic ``schema_version: "2.0"`` JSON-serializable dataset
    consumed directly by ``realworld-benchmark/train_heuristics.py`` and
    ``realworld-benchmark/ablate_tier2_gnn.py``.
    """
    samples: list[dict[str, Any]] = []
    for target_id in sorted(labeling_results_by_target.keys()):
        res = labeling_results_by_target[target_id]
        feat_payload = feature_payloads_by_target.get(target_id, {})
        fn_by_name = {str(f["name"]): f for f in feat_payload.get("functions", ()) if "name" in f}
        proj_id = canonical_project_id(res.target_id, explicit_project_id=res.project_id)
        for fl in res.function_labels:
            feat_entry = fn_by_name.get(fl.function_name)
            if feat_entry is None:
                continue
            vec = _extract_v2_feature_vector(feat_entry)
            part_dict = (
                fl.partitioning_label.to_dict()
                if fl.partitioning_label is not None
                else FunctionPartitioningLabel(conditioned_on_domains=fl.selected_domains).to_dict()
            )
            sample: dict[str, Any] = {
                "target_id": res.target_id,
                "project_id": proj_id,
                "function_name": fl.function_name,
                "features": {name: vec[i] for i, name in enumerate(CIL_FUNCTION_FEATURE_NAMES)},
                "feature_vector": vec,
                "labels": {d: int(fl.domain_labels.get(d, 0)) for d in CANDIDATE_DOMAINS},
                "partitioning_labels": part_dict,
                "selected_domains": list(fl.selected_domains),
                "callgraph_hop": fl.callgraph_hop,
                "baseline_alarms": fl.baseline_alarms,
                "final_alarms": fl.final_alarms,
                "baseline_wall_s": round(fl.baseline_wall_s, 4),
                "final_wall_s": round(fl.final_wall_s, 4),
                "loops": list(feat_entry.get("loops", ())),
                "branches": list(feat_entry.get("branches", ())),
            }
            cfg_graph = feat_entry.get("cfg_wto_graph")
            if isinstance(cfg_graph, Mapping):
                sample["cfg_wto_graph"] = dict(cfg_graph)
            samples.append(sample)
    return {
        "schema_version": DATASET_SCHEMA_VERSION,
        "kind": "cil_heuristics_dataset",
        "feature_names": list(CIL_FUNCTION_FEATURE_NAMES),
        "candidate_domains": list(CANDIDATE_DOMAINS),
        "partitioning_slevel_buckets": list(PARTITIONING_SLEVEL_BUCKETS),
        "partitioning_unroll_buckets": list(PARTITIONING_UNROLL_BUCKETS),
        "sample_count": len(samples),
        "samples": samples,
    }


def export_training_dataset(dataset: Mapping[str, Any], out_path: str | pathlib.Path) -> pathlib.Path:
    """Write a CIL heuristics feature/label dataset to disk with LF line endings."""
    path = pathlib.Path(out_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(dataset, indent=2, sort_keys=False) + "\n"
    path.write_bytes(text.replace("\r\n", "\n").encode("utf-8"))
    return path


def load_training_dataset(path: str | pathlib.Path) -> dict[str, Any]:
    """Load and validate a v1.0 (24-feature) or v2.0 (32-feature) CIL heuristics dataset."""
    data: dict[str, Any] = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    if data.get("kind") != "cil_heuristics_dataset":
        raise ValueError(f"Unexpected dataset kind: {data.get('kind')!r}")
    schema_version = str(data.get("schema_version", DATASET_SCHEMA_VERSION_V1))
    fnames = tuple(data.get("feature_names", ()))
    if schema_version == DATASET_SCHEMA_VERSION_V1:
        if fnames != CIL_FUNCTION_FEATURE_NAMES_V1:
            raise ValueError("Dataset v1.0 feature_names do not match CIL_FUNCTION_FEATURE_NAMES_V1")
    elif schema_version == DATASET_SCHEMA_VERSION:
        if fnames != CIL_FUNCTION_FEATURE_NAMES:
            raise ValueError("Dataset v2.0 feature_names do not match CIL_FUNCTION_FEATURE_NAMES")
    else:
        raise ValueError(f"Unsupported dataset schema_version: {schema_version!r}")
    return data


# ---------------------------------------------------------------------------
# Sparse-Label Corpus Expansion (bitwise, sign, taint) & Project-ID Isolation
# ---------------------------------------------------------------------------

_TAINT_ANNOT_RE = re.compile(r"\\tainted\s*\(|/\*@[^*]*\btaint\b", re.DOTALL)
_REPORT_VALID_RE = re.compile(r"\[\s*Valid\s*\]")
_REPORT_UNKNOWN_RE = re.compile(r"\[\s*-\s*\]")
_REPORT_INVALID_RE = re.compile(r"\[\s*Invalid[^\]]*\]")

VERKER_SPARSE_PRIORITY_IDS: tuple[str, ...] = (
    "strscpy",
    "memchr_inv",
    "ctype",
    "hex2bin",
    "kstrtobool",
    "_parse_integer_fixup_radix",
    "memchr",
    "memcmp",
    "memscan",
    "skip_spaces",
    "strcasecmp",
    "strcmp",
    "strcspn",
    "strncmp",
    "strnstr",
    "strpbrk",
    "strrchr",
    "strspn",
    "sysfs_streq",
)


def canonical_project_id(
    target_id: str,
    *,
    family: str | None = None,
    explicit_project_id: str | None = None,
) -> str:
    """Return canonical cross-project CV grouping key for a target."""
    if explicit_project_id is not None and explicit_project_id.strip():
        return explicit_project_id.strip()
    tid = target_id.strip()
    if family == "verker" or tid.startswith("verker_"):
        return VERKER_PROJECT_ID
    if not tid:
        raise ValueError("Target must provide a non-empty target_id or project_id")
    return tid


def validate_project_isolation(
    corpus_targets: Sequence[Mapping[str, Any]],
    expansion_targets: Sequence[Mapping[str, Any]],
    *,
    strict: bool = True,
) -> dict[str, Any]:
    """Audit strict cross-project CV isolation between corpus and expansion manifests."""
    corpus_projs = {
        canonical_project_id(
            str(t.get("id", "")),
            family=str(t.get("family", "")),
            explicit_project_id=str(t.get("project_id", "")) or None,
        )
        for t in corpus_targets
    }
    expansion_projs = {
        canonical_project_id(
            str(t.get("id", "")),
            family=str(t.get("family", "")),
            explicit_project_id=str(t.get("project_id", "")) or None,
        )
        for t in expansion_targets
    }
    verker_projs = {
        canonical_project_id(
            str(t.get("id", "")),
            family=str(t.get("family", "")),
            explicit_project_id=str(t.get("project_id", "")) or None,
        )
        for t in expansion_targets
        if str(t.get("family", "")) == "verker" or str(t.get("id", "")).startswith("verker_")
    }
    overlap = sorted(corpus_projs & expansion_projs)
    verker_ok = (not verker_projs) or (verker_projs == {VERKER_PROJECT_ID})
    if strict and overlap:
        raise ValueError(f"Cross-project CV leakage detected between corpus and expansion: {overlap}")
    if strict and not verker_ok:
        raise ValueError(f"All VerKer targets must map to {VERKER_PROJECT_ID!r}, got {sorted(verker_projs)}")
    return {
        "corpus_project_count": len(corpus_projs),
        "expansion_project_count": len(expansion_projs),
        "overlap": overlap,
        "verker_grouped_single_project": verker_ok,
        "isolated": (not overlap) and verker_ok,
    }


def has_taint_annotations(source_text: str) -> bool:
    """True when C source text carries explicit ACSL taint annotations (``\\tainted`` / ``/*@ taint ... */``)."""
    return bool(_TAINT_ANNOT_RE.search(source_text))


def parse_taint_report_statuses(report_stdout: str) -> dict[str, int]:
    """Parse Frama-C ``-report`` output lines into property verdict counts for taint probes."""
    valid = 0
    unknown = 0
    invalid = 0
    for line in report_stdout.splitlines():
        if _REPORT_VALID_RE.search(line):
            valid += 1
        elif _REPORT_INVALID_RE.search(line):
            invalid += 1
        elif _REPORT_UNKNOWN_RE.search(line):
            unknown += 1
    return {
        "valid": valid,
        "unknown": unknown,
        "invalid": invalid,
        "total": valid + unknown + invalid,
    }


def should_accept_taint_activation(
    cvalue_statuses: Mapping[str, int],
    taint_statuses: Mapping[str, int],
    *,
    has_taint_annot: bool,
    trial_succeeded: bool,
    trial_wall_s: float,
    max_wall_s: float | None = None,
) -> tuple[bool, str]:
    """Label ``verified-taint`` strictly via taint/secure-flow assertions, never RTE deltas."""
    if not has_taint_annot:
        return (False, "no_taint_annotations_rte_only")
    if not trial_succeeded:
        return (False, "trial_failed_or_timed_out")
    if max_wall_s is not None and trial_wall_s > max_wall_s:
        return (False, "exceeded_wall_budget")

    base_valid = int(cvalue_statuses.get("valid", 0))
    trial_valid = int(taint_statuses.get("valid", 0))
    base_unknown = int(cvalue_statuses.get("unknown", 0))
    trial_unknown = int(taint_statuses.get("unknown", 0))
    base_invalid = int(cvalue_statuses.get("invalid", 0))
    trial_invalid = int(taint_statuses.get("invalid", 0))

    if trial_invalid > base_invalid:
        return (False, "taint_invalid_regression")
    if trial_valid > base_valid or trial_unknown < base_unknown:
        return (True, "accepted_taint_assertion_precision_gain")
    return (False, "no_taint_assertion_gain")


def build_verker_sparse_label_manifest(
    verker_manifest_path: str | pathlib.Path,
    *,
    verker_dir: str = "/home/opam/corpus/verker",
    include_wp_hard: bool = True,
    target_ids: Sequence[str] | None = None,
    timeout_seconds: int = 60,
) -> dict[str, Any]:
    """Build an offline VerKer sparse-label probe manifest grouped under ``project_id="verker_linux"``."""
    raw: dict[str, Any] = json.loads(pathlib.Path(verker_manifest_path).read_text(encoding="utf-8"))
    wanted = set(target_ids) if target_ids is not None else set(VERKER_SPARSE_PRIORITY_IDS)
    targets: list[dict[str, Any]] = []

    if include_wp_hard:
        for entry in raw.get("wp_hard_fixtures", ()):
            fid = str(entry["id"])
            if fid not in wanted:
                continue
            src = str(entry["source"])
            hints = ["bitwise", "sign"] if fid in ("strscpy", "memchr_inv", "ctype") else ["bitwise"]
            targets.append(
                {
                    "id": f"verker_{fid}",
                    "verker_function_id": fid,
                    "project_id": VERKER_PROJECT_ID,
                    "family": "verker",
                    "docker_image": str(raw.get("docker_image", "framac-verker-corpus:local")),
                    "workdir": verker_dir,
                    "machdep": "gcc_x86_64",
                    "cpp_extra_args": f"-CC -I{verker_dir}/src",
                    "fc_flags": ["-pp-annot", "-eva-no-builtins-auto", "-lib-entry", "-main", fid],
                    "sources_files": [f"{verker_dir}/{src}"],
                    "labeling_mode": "rte_alarms",
                    "sparse_domain_hints": hints,
                    "timeout_seconds": timeout_seconds,
                }
            )

    for entry in raw.get("proved_functions", ()):
        fid = str(entry["id"])
        if fid not in wanted:
            continue
        src = str(entry["source"])
        link_deps = [f"{verker_dir}/src/{dep}.c" for dep in entry.get("link_deps", ())]
        if bool(entry.get("has_fuzz_main", False)):
            macro = "-DFUZZ_MAIN"
            main_fn = "LLVMFuzzerTestOneInput"
            extra_flags = ["-pp-annot", "-eva-no-builtins-auto", "-main", main_fn]
        else:
            macro = "-DDUMMY_MAIN"
            main_fn = "main"
            extra_flags = ["-pp-annot", "-eva-no-builtins-auto", "-main", main_fn]
        hints = (
            ["bitwise", "sign"]
            if fid in ("hex2bin", "kstrtobool", "_parse_integer_fixup_radix", "memcmp", "strcmp")
            else ["bitwise"]
        )
        targets.append(
            {
                "id": f"verker_{fid}",
                "verker_function_id": fid,
                "project_id": VERKER_PROJECT_ID,
                "family": "verker",
                "docker_image": str(raw.get("docker_image", "framac-verker-corpus:local")),
                "workdir": verker_dir,
                "machdep": "gcc_x86_64",
                "cpp_extra_args": f"-CC -I{verker_dir}/src {macro}",
                "fc_flags": extra_flags,
                "sources_files": [f"{verker_dir}/{src}", *link_deps],
                "labeling_mode": "rte_alarms",
                "sparse_domain_hints": hints,
                "timeout_seconds": timeout_seconds,
            }
        )

    targets.sort(key=lambda t: str(t["id"]))
    return {
        "schema_version": DATASET_SCHEMA_VERSION,
        "kind": "verker_sparse_label_manifest",
        "project_id": VERKER_PROJECT_ID,
        "docker_image": str(raw.get("docker_image", "framac-verker-corpus:local")),
        "target_count": len(targets),
        "targets": targets,
    }


def build_sparse_label_expansion_manifest(
    repo_root: str | pathlib.Path,
    *,
    verker_manifest_path: str | pathlib.Path | None = None,
    verker_dir: str = "/home/opam/corpus/verker",
    include_verker: bool = True,
    include_case_studies: bool = True,
    include_probes: bool = True,
    timeout_seconds: int = 90,
) -> dict[str, Any]:
    """Build a unified sparse-label expansion manifest with strict ``project_id`` isolation.

    Combines:
      - VerKer Linux kernel bitwise/mem/string targets (single ``project_id="verker_linux"``),
      - Verified crypto case studies (``case_aes128``, ``case_sha3_kdf``,
        ``case_mlkem1024``, ``case_ecgdsa``, ``case_p384``),
      - Dedicated bitwise, sign, and taint-annotation-aware probes
        (``probe_bitwise_oracle``, ``probe_sign_oracle``, ``probe_taint_live``).
    """
    root = pathlib.Path(repo_root)
    targets: list[dict[str, Any]] = []

    if include_verker:
        vm_path = (
            pathlib.Path(verker_manifest_path)
            if verker_manifest_path is not None
            else root / "realworld-benchmark" / "verker_manifest.json"
        )
        if vm_path.is_file():
            vm = build_verker_sparse_label_manifest(
                vm_path,
                verker_dir=verker_dir,
                include_wp_hard=True,
                timeout_seconds=min(timeout_seconds, 60),
            )
            targets.extend(vm["targets"])

    if include_case_studies:
        case_specs: tuple[tuple[str, str, list[str], list[str]], ...] = (
            (
                "case_aes128",
                "aes128-case-study/c",
                ["aes128.c", "aes128_kat_harness.c"],
                ["bitwise"],
            ),
            (
                "case_sha3_kdf",
                "sha3-kdf-case-study/c",
                ["sha3_keccak.c", "sha384_core.c", "hmac_hkdf.c", "sha3_kdf_kat_harness.c"],
                ["bitwise"],
            ),
            (
                "case_mlkem1024",
                "mlkem1024-case-study/c",
                [
                    "mlkem1024_codec.c",
                    "mlkem1024_ntt.c",
                    "mlkem1024_pke.c",
                    "mlkem1024_kem.c",
                    "mlkem1024_kat_harness.c",
                ],
                ["bitwise", "sign"],
            ),
            (
                "case_ecgdsa",
                "ecgdsa-case-study/c",
                [
                    "bp256_field.c",
                    "bp256_scalar.c",
                    "bp256_curve.c",
                    "bp256_ecgdsa.c",
                    "bp256_kat_harness.c",
                ],
                ["bitwise", "sign"],
            ),
            (
                "case_p384",
                "p384-case-study/c",
                [
                    "p384_field.c",
                    "p384_scalar.c",
                    "p384_curve.c",
                    "p384_ecdsa.c",
                    "p384_kat_harness.c",
                ],
                ["bitwise", "sign"],
            ),
        )
        for pid, rel_dir, files, hints in case_specs:
            rel_sources = [f"{rel_dir}/{fn}" for fn in files]
            targets.append(
                {
                    "id": pid,
                    "project_id": pid,
                    "family": "crypto_case_study",
                    "docker_image": "framac-dropin-src:local",
                    "workdir": rel_dir,
                    "machdep": "x86_64",
                    "cpp_extra_args": f"-I{rel_dir}",
                    "fc_flags": ["-main", "main"],
                    "sources_files": rel_sources,
                    "labeling_mode": "rte_alarms",
                    "sparse_domain_hints": hints,
                    "timeout_seconds": timeout_seconds,
                }
            )

    if include_probes:
        targets.append(
            {
                "id": "probe_bitwise_oracle",
                "project_id": "probe_bitwise_oracle",
                "family": "domain_probe",
                "docker_image": "framac-dropin-src:local",
                "workdir": "bitwise-offsm-verified/diff",
                "machdep": "x86_64",
                "cpp_extra_args": "",
                "fc_flags": ["-main", "main"],
                "sources_files": ["bitwise-offsm-verified/diff/c99_bitwise_offsm_oracle.c"],
                "labeling_mode": "rte_alarms",
                "sparse_domain_hints": ["bitwise"],
                "timeout_seconds": min(timeout_seconds, 60),
            }
        )
        targets.append(
            {
                "id": "probe_sign_oracle",
                "project_id": "probe_sign_oracle",
                "family": "domain_probe",
                "docker_image": "framac-dropin-src:local",
                "workdir": "inout-sign-verified/diff",
                "machdep": "x86_64",
                "cpp_extra_args": "",
                "fc_flags": ["-main", "main"],
                "sources_files": ["inout-sign-verified/diff/c99_inout_sign_oracle.c"],
                "labeling_mode": "rte_alarms",
                "sparse_domain_hints": ["sign"],
                "timeout_seconds": min(timeout_seconds, 60),
            }
        )

        # Taint-annotation-aware live probes: labeled strictly via \tainted / secure-flow
        # assertions rather than fabricating RTE alarm labels.
        taint_live_dir = root / "taint-verified" / "diff" / "live"
        taint_files: list[str] = []
        if taint_live_dir.is_dir():
            for c_file in sorted(taint_live_dir.glob("ctrl_*.c")):
                if has_taint_annotations(c_file.read_text(encoding="utf-8", errors="replace")):
                    taint_files.append(f"taint-verified/diff/live/{c_file.name}")
        if not taint_files:
            taint_files = ["taint-verified/diff/live/ctrl_1_rec_unscope.c"]
        for c_rel in taint_files:
            stem = pathlib.Path(c_rel).stem
            targets.append(
                {
                    "id": f"probe_taint_live_{stem}",
                    "project_id": "probe_taint_live",
                    "family": "taint_probe",
                    "docker_image": "framac-dropin-src:local",
                    "workdir": "taint-verified/diff/live",
                    "machdep": "x86_64",
                    "cpp_extra_args": "",
                    "fc_flags": ["-main", "main"],
                    "sources_files": [c_rel],
                    "labeling_mode": "taint_assertion",
                    "has_taint_annotations": True,
                    "sparse_domain_hints": ["taint"],
                    "timeout_seconds": min(timeout_seconds, 60),
                }
            )

    distinct_projects = sorted({str(t["project_id"]) for t in targets})
    return {
        "schema_version": DATASET_SCHEMA_VERSION,
        "kind": "sparse_label_expansion_manifest",
        "project_ids": distinct_projects,
        "target_count": len(targets),
        "targets": targets,
    }
