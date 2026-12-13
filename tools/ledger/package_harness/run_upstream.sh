#!/bin/bash
# Build upstream master from a git bundle on top of the image's tree, install it, run all reproducers.
set -u
W=${W:-/tmp/w}; export W
cd /home/opam/frama-c || exit 2
git fetch -q "$W/up.bundle" 'refs/remotes/upstream/master:refs/heads/upmaster' || { echo "fetch failed"; exit 2; }
git checkout -q -f upmaster && git clean -fdq
echo "upstream head: $(git log -1 --format='%H %ad %s' --date=short)"
b0=$(date +%s)
if ! timeout 5400 opam exec -- dune build @install -j 24 > /tmp/up_build.log 2>&1; then
  echo "build failed"; tail -n 30 /tmp/up_build.log; exit 3
fi
opam exec -- dune install --release --prefix /home/opam/.opam/5.5 > /tmp/up_install.log 2>&1 || { echo "install failed"; tail -n 20 /tmp/up_install.log; exit 3; }
echo "build+install seconds: $(( $(date +%s) - b0 ))"
JOBS=8 bash "$W/run_stock.sh" upstream "$@"
