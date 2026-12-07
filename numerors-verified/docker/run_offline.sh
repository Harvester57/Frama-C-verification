#!/bin/sh
# Offline runners for numerors-verified (docker create --network=none +
# docker cp + docker start -a + docker cp + docker rm -f; no bind mounts).
#
# usage (from the repository root, in Git Bash or any POSIX shell):
#   sh numerors-verified/docker/run_offline.sh verify       # rocq/verify.sh in numerors-rocq:local
#   sh numerors-verified/docker/run_offline.sh diff         # diff/run_diff.sh in framac-analysis:latest
#   sh numerors-verified/docker/run_offline.sh live-master  # diff/live/check_live.py in framac-master-audit:438c6df4
#
# The verify run copies back rocq/rocq_report.json and rocq/extracted/; the
# diff run copies back diff/diff_report.json; the live-master run copies back
# diff/live_master_report.json.  Set EXPECT_COMMITTED_EXTRACTION=1 to make
# verify.sh fail when the extraction differs from the committed files.
set -eu

MODE="${1:-verify}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -z "$ROOT" ] || [ ! -d "$ROOT/numerors-verified" ]; then
  echo "ERROR: cannot resolve the repository root from $0" >&2
  exit 2
fi
STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

case "$MODE" in
  verify)
    for d in ival-verified fval-verified offsetmap-verified cvalue-verified model-verified numerors-verified; do
      mkdir -p "$STAGE/src/$d"
      cp -r "$ROOT/$d/rocq" "$STAGE/src/$d/rocq"
    done
    cid=$(docker create --network=none -e EXPECT_COMMITTED_EXTRACTION="${EXPECT_COMMITTED_EXTRACTION:-0}" \
      numerors-rocq:local bash -c \
      'cp -r /tmp/src /tmp/work && cd /tmp/work/numerors-verified/rocq && bash verify.sh')
    docker cp "$STAGE/src" "$cid:/tmp/src" >/dev/null
    rc=0
    docker start -a "$cid" || rc=$?
    if [ "$rc" -eq 0 ]; then
      docker cp "$cid:/tmp/work/numerors-verified/rocq/rocq_report.json" "$ROOT/numerors-verified/rocq/rocq_report.json"
      docker cp "$cid:/tmp/work/numerors-verified/rocq/extracted/." "$ROOT/numerors-verified/rocq/extracted/"
    fi
    docker rm -f "$cid" >/dev/null
    exit "$rc"
    ;;
  diff)
    mkdir -p "$STAGE/src"
    cp -r "$ROOT/numerors-verified" "$STAGE/src/numerors-verified"
    cid=$(docker create --network=none -e DIFF_SEED="${DIFF_SEED:-42}" \
      -e DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-3000}" -e DIFF_SNIPPETS="${DIFF_SNIPPETS:-40}" \
      --memory=6g --entrypoint bash "${FRAMAC_IMAGE:-framac-analysis:latest}" -c \
      'cp -r /tmp/src /tmp/work && cd /tmp/work/numerors-verified && bash diff/run_diff.sh')
    docker cp "$STAGE/src" "$cid:/tmp/src" >/dev/null
    rc=0
    docker start -a "$cid" || rc=$?
    docker cp "$cid:/tmp/work/numerors-verified/diff/diff_report.json" \
      "$ROOT/numerors-verified/diff/diff_report.json" >/dev/null 2>&1 || true
    docker rm -f "$cid" >/dev/null
    exit "$rc"
    ;;
  live-master)
    mkdir -p "$STAGE/src"
    cp -r "$ROOT/numerors-verified" "$STAGE/src/numerors-verified"
    cid=$(docker create --network=none -e LIVE_TARGET=master --memory=6g \
      --entrypoint bash "${FRAMAC_MASTER_IMAGE:-framac-master-audit:438c6df4}" -c \
      'cp -r /tmp/src /tmp/work && cd /tmp/work/numerors-verified && python3 diff/live/check_live.py diff/live /tmp/live_out diff/live_master_report.json')
    docker cp "$STAGE/src" "$cid:/tmp/src" >/dev/null
    rc=0
    docker start -a "$cid" || rc=$?
    docker cp "$cid:/tmp/work/numerors-verified/diff/live_master_report.json" \
      "$ROOT/numerors-verified/diff/live_master_report.json" >/dev/null 2>&1 || true
    docker rm -f "$cid" >/dev/null
    exit "$rc"
    ;;
  *)
    echo "usage: $0 verify|diff|live-master" >&2
    exit 2
    ;;
esac
