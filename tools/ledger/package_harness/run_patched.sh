#!/bin/bash
# Control run: apply each package's own patch on the image's upstream tree (branch master),
# rebuild, install over the image's prefix, and rerun the package reproducer.
# Usage: run_patched.sh <tag> NN...   (sequential; one container per queue)
# Writes $W/out/<tag>/NN.{am,build,log,rc,secs,status} and a summary line per package.
set -u
W=${W:-/tmp/w}; export W
tag=$1; shift
BJ=${BJ:-6}
export PATH=/home/opam/.opam/5.5/bin:$PATH
ulimit -c 1 2>/dev/null || true
cd /home/opam/frama-c || exit 2
mkdir -p "$W/out/$tag"
o=$W/out/$tag
for nn in "$@"; do
  patch=$(ls "$W"/patches/"$nn"-*.patch 2>/dev/null | head -n 1)
  if [ -z "$patch" ]; then echo "no-patch" > "$o/$nn.status"; echo "[$tag] $nn no-patch"; continue; fi
  git checkout -q -f master && git clean -fdq && git checkout -q -B "p$nn" master
  if ! git -c user.name=audit -c user.email=audit@example.invalid am --keep-non-patch --3way "$patch" > "$o/$nn.am" 2>&1; then
    git am --abort >/dev/null 2>&1
    echo "patch-does-not-apply" > "$o/$nn.status"; echo "[$tag] $nn patch-does-not-apply"; continue
  fi
  git log --format='%h %s' master..HEAD >> "$o/$nn.am"
  git diff --stat master..HEAD >> "$o/$nn.am"
  b0=$(date +%s)
  if ! timeout 3600 opam exec -- dune build @install -j "$BJ" > "$o/$nn.build" 2>&1; then
    echo "build-failed" > "$o/$nn.status"; echo "[$tag] $nn build-failed"; continue
  fi
  if ! opam exec -- dune install --release --prefix /home/opam/.opam/5.5 >> "$o/$nn.build" 2>&1; then
    echo "install-failed" > "$o/$nn.status"; echo "[$tag] $nn install-failed"; continue
  fi
  b1=$(date +%s)
  echo "build+install seconds: $((b1-b0))" >> "$o/$nn.build"
  d=/tmp/repro-$nn-$tag
  rm -rf "$d"; mkdir -p "$d"; cp "$W"/repro/"$nn"-* "$d"/
  sed -i 's/prlimit --core=0/prlimit --core=1:1/g' "$d"/*.sh
  sh_=$(ls "$d"/"$nn"-*.sh | head -n 1)
  s0=$(date +%s.%N)
  (cd "$d" && timeout 1800 sh "$(basename "$sh_")") > "$o/$nn.log" 2>&1
  rc=$?
  s1=$(date +%s.%N)
  echo "$rc" > "$o/$nn.rc"
  echo "$s0 $s1" | awk '{printf "%.1f\n", $2-$1}' > "$o/$nn.secs"
  echo "ran" > "$o/$nn.status"
  echo "[$tag] $nn patched exit=$rc (build $((b1-b0))s)"
done
# Leave the tree on master; the container is discarded afterwards.
git checkout -q -f master
echo "done $tag"
