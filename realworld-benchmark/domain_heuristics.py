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

import pathlib
import re
import subprocess
import tempfile
from collections.abc import Callable, Iterable, Sequence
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
