#!/bin/bash
# check.sh [record] : clean build of everything against the prebuilt mathlib, then compare statements and axioms with cover.txt (the theorems), parts.txt (the hand parts) and audit.txt (the checker)
# Files are built level by level (a level imports only earlier ones) by lc.sh: with the job queue of the author's machine if there is one, else JOBS=n files at a time.
cd "$(dirname "$0")"; rm -rf .out
python3 - > .levels <<'P'
import re
lev={}
def l(f):
    if f not in lev: lev[f]=1+max([l(d) for d in re.findall(r'(?m)^import KSums\.(\w+)',open(f'KSums/{f}.lean').read())]+[0])
    return lev[f]
l('Audit'); l('AuditParts'); l('AuditCover')
for k in range(1,max(lev.values())+1): print(*sorted(f for f in lev if lev[f]==k))
P
if grep -nE '(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|debug\.[A-Za-z]+)($|[^A-Za-z_])' KSums/*.lean; then echo "FAIL: forbidden word"; exit 1; fi
while read -r l; do ./lc.sh $l > /dev/null < /dev/null; done < .levels
if grep -HE "error|warning|sorry" $(for f in $(cat .levels); do echo .out/$f.log; done); then echo FAIL; exit 1; fi
for f in $(cat .levels); do [ -f .out/KSums/$f.olean ] || { echo "FAIL: $f not built"; exit 1; }; done
if cat .out/Audit*.log | tr '\n' ' ' | grep -oE 'depends on axioms: *\[[^]]*\]' | grep -oE '\[.*\]' | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical.choice|Quot.sound'; then echo "FAIL: an axiom that is not standard"; exit 1; fi
if [ "$1" = record ]; then cp .out/Audit.log audit.txt; cp .out/AuditParts.log parts.txt; cp .out/AuditCover.log cover.txt; fi
diff .out/Audit.log audit.txt && diff .out/AuditParts.log parts.txt && diff .out/AuditCover.log cover.txt && echo "OK: no errors, no warnings, standard axioms"
