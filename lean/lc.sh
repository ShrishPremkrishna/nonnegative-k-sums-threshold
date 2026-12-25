#!/bin/bash
# lc.sh File ... : compile KSums/File.lean against the prebuilt mathlib, writing .olean files in .out, errors in .out/File.log, time and memory (on a Mac) in .out/File.time
# With the job queue `jobq` of the machine this was written on (GB=n reserves n GB per file), otherwise JOBS=n files at a time (4; a file needs up to 5 GB).
cd "$(dirname "$0")"; P=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd) || exit 1; mkdir -p .out/KSums
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean; LP=$PWD/.out; for d in $P/*/; do LP=$LP:$d.lake/build/lib/lean; done
cmd() { TM=; [ "$(uname)" = Darwin ] && TM="/usr/bin/time -l -o .out/$1.time"; echo "cd '$PWD' && $TM $LEAN -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -o .out/KSums/$1.olean KSums/$1.lean > .out/$1.log 2>&1"; }
if [ "$1" = --one ]; then LEAN_PATH=$LP bash -c "$(cmd $2)"; exit 0; fi
if command -v jobq > /dev/null; then
  for f in "$@"; do id=$(jobq add --class build --cores 1 --gb ${GB:-2} -- env LEAN_PATH=$LP bash -c "$(cmd $f)" | grep -oE 'j[0-9]+' | head -1); ids="$ids $id"; done
  for i in $ids; do while jobq wait $i >/dev/null 2>&1; [ $? = 75 ]; do :; done; done
else printf '%s\n' "$@" | xargs -P ${JOBS:-4} -n 1 ./lc.sh --one; fi
for f in "$@"; do echo "== $f"; head -c ${MAXC:-6000} .out/$f.log; done
