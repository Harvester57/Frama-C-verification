#!/bin/bash
# Run each package reproducer on the pristine Frama-C install of the image.
# Usage: run_stock.sh <tag> NN...   (runs in parallel, JOBS at a time)
# Writes $W/out/<tag>/NN.log (verbatim combined output) and NN.rc, NN.secs.
set -u
W=${W:-/tmp/w}; export W
tag=$1; shift
JOBS=${JOBS:-6}
export PATH=/home/opam/.opam/5.5/bin:$PATH
ulimit -c 1 2>/dev/null || true
mkdir -p $W/out/"$tag"
{
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "frama-c: $(frama-c -version)"
  echo "tree: $(git -C /home/opam/frama-c log -1 --format='%H') modified=$(git -C /home/opam/frama-c status --porcelain --untracked-files=no | wc -l)"
  echo "gcc: $(gcc --version | head -1)"
  echo "clang: $(clang --version | head -1)"
  echo "alt-ergo: $(alt-ergo --version 2>&1 | head -1)"
  echo "why3: $(why3 --version 2>&1 | head -1)"
} > $W/out/"$tag"/ENV.txt

one() {
  nn=$1; tag=$2
  d=/tmp/repro-$nn-$tag
  rm -rf "$d"; mkdir -p "$d"; cp $W/repro/"$nn"-* "$d"/
  sed -i 's/prlimit --core=0/prlimit --core=1:1/g' "$d"/*.sh
  sh_=$(ls "$d"/"$nn"-*.sh | head -n 1)
  start=$(date +%s.%N)
  (cd "$d" && timeout 1800 sh "$(basename "$sh_")") > $W/out/"$tag"/"$nn".log 2>&1
  rc=$?
  end=$(date +%s.%N)
  echo "$rc" > $W/out/"$tag"/"$nn".rc
  echo "$start $end" | awk '{printf "%.1f\n", $2-$1}' > $W/out/"$tag"/"$nn".secs
  echo "[$tag] $nn exit=$rc"
}
export -f one
printf '%s\n' "$@" | xargs -P "$JOBS" -I{} bash -c 'one "$@"' _ {} "$tag"
echo "done $tag"
