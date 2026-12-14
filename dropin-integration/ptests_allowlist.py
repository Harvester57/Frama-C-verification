"""The allowlist a layer report of dropin-integration checks the upstream ptests against.

tools/ledger/attribution.py writes `<layer>/ptests_classification.json` from the ablation records
(ledger/ablation.json, ledger/ablation_tier2.json); `python tools/ledger/render_docs.py --check` fails when a
file is stale. This module reads only those files, with the standard library, so a layer run on a staged copy
of dropin-integration/ needs nothing else.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def allowlist(layer: str, dropin: Path = HERE) -> dict[str, dict[str, str]]:
    """Every case with an attributed change at a Tier 1 step up to the end of the layer's stack, in the two
    buckets the reports count. soundness_fix holds a change whose computed impact is soundness; precision holds
    every other attributed change, most of them "not computed". A change whose attribution is "none" is left out,
    so a report counts it as unexpected."""
    files = {
        p.parent.name: json.loads(p.read_text(encoding="utf-8"))
        for p in sorted(dropin.glob("*/ptests_classification.json"))
    }
    upto = files[files[layer]["tier1"]["stack_ends_at"]]["tier1"]["step"]
    out: dict[str, dict[str, str]] = {}
    for name, data in sorted(files.items(), key=lambda kv: kv[1]["tier1"]["step"] or 0):
        step = data["tier1"]["step"]
        if step is None or step > upto:
            continue
        for key, e in data["classifications"].items():
            if e["attribution"] != "none":
                bucket = "soundness_fix" if e["category"] == "soundness" else "precision"
                out[key] = {"category": bucket, "reason": e["reason"], "layer": name}
    return out
