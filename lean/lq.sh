#!/bin/bash
# lq.sh File ... : compile independent files KSums/File.lean at once, directly (no queue); for single quick files
cd "$(dirname "$0")"; P=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd) || exit 1; mkdir -p .out/KSums
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean; LP=$PWD/.out; for d in $P/*/; do LP=$LP:$d.lake/build/lib/lean; done; export LEAN_PATH=$LP
for f in "$@"; do timeout ${TL:-50} $LEAN -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -o .out/KSums/$f.olean KSums/$f.lean > .out/$f.log 2>&1 || [ $? != 124 ] || echo "error: TIMEOUT" >> .out/$f.log & done; wait
for f in "$@"; do echo "== $f"; head -c ${MAXC:-6000} .out/$f.log; done
