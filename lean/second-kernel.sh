#!/bin/bash
# second-kernel.sh : after check.sh, two kernels written independently of Lean's read the four final theorems with everything they use, mathlib included.
# leanexport, con-leche and nanoda_bin come with the Lean toolchain. The first run also compares with Challenge.lean, which states the theorems from KSums/Statement.lean alone.
cd "$(dirname "$0")"; P=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd) || exit 1; export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin:$PATH
LP=$PWD/.out; for d in $P/*/; do LP=$LP:$d.lake/build/lib/lean; done; O=.out/second; mkdir -p $O/ch; T="KSums.exactMinimum KSums.threshold KSums.theoremA KSums.theoremABound"
LEAN_PATH=$LP lean -o $O/ch/Challenge.olean Challenge.lean > /dev/null && LEAN_PATH=$O/ch:$LP leanexport Challenge -- $T > $O/challenge.ndjson && LEAN_PATH=$LP leanexport KSums.CoverAll -- $T > $O/all.ndjson || { echo "FAIL: export"; exit 1; }
con-leche --jobs=${JOBS:-2} --compare $O/challenge.ndjson $O/all.ndjson || { echo "FAIL: con-leche"; exit 1; }
echo "{\"export_file_path\": \"$PWD/$O/all.ndjson\", \"use_stdin\": false, \"permitted_axioms\": [\"propext\",\"Classical.choice\",\"Quot.sound\"], \"unpermitted_axiom_hard_error\": true, \"nat_extension\": true, \"string_extension\": true, \"num_threads\": ${JOBS:-2}}" > $O/nanoda.json
nanoda_bin $O/nanoda.json || { echo "FAIL: nanoda"; exit 1; }
rm -rf $O; echo "OK: both kernels accept, and the theorems are those of Challenge.lean"
