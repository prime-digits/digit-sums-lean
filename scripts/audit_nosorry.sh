#!/bin/bash
# usage: audit_nosorry.sh [--allow-known] <modules-file> [chunk-size]
# Gate check: no constant defined in a DigitSums module depends on sorryAx, apart from the
# frozen Spec stubs declared in DigitSums/AuditNoSorry.lean.
# The check body is taken verbatim from DigitSums/AuditNoSorry.lean (below its AUDIT-BODY marker);
# this script only supplies the import lists. Modules are imported in chunks (default 100); a chunk
# whose imports clash (e.g. the public H4.IntSkeleton vs H4.IntAll, which redeclare the same
# names by design) is split in two, recursively, until it imports. One lean process at a time.
# Exit status: 0 iff every chunk ran and passed.
set -u
# --allow-known: also accept the KNOWN-CONDITIONAL list of AuditNoSorry.lean (sets AUDIT_ALLOW_KNOWN=1)
export AUDIT_ALLOW_KNOWN=0
if [ "${1:-}" = "--allow-known" ]; then export AUDIT_ALLOW_KNOWN=1; shift; fi
MODS=${1:?usage: audit_nosorry.sh [--allow-known] <modules-file> [chunk-size]}
CH=${2:-100}
R=${LCROOT:-/home/claude/d1220}
LEAN=~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean
PK=$R/.lake/packages; LP=""
for p in $(ls $PK); do LP="$LP:$PK/$p/.lake/build/lib/lean"; done
export LEAN_PATH="${LP#:}:$R/build"
W=${AUDIT_WORK:-/tmp/audit_nosorry.$$}; mkdir -p $W
BODY=$W/body.lean
sed -n '/^-- AUDIT-BODY/,$p' $R/DigitSums/AuditNoSorry.lean > $BODY
[ -s $BODY ] || { echo "no AUDIT-BODY marker in $R/DigitSums/AuditNoSorry.lean"; exit 2; }
grep -v '^\s*$' "$MODS" | grep -v '^#' > $W/all.txt
N=$(wc -l < $W/all.txt)
# missing oleans are a failure, not a skip
miss=0
while read m; do [ -f "$R/build/${m//.//}.olean" ] || { echo "MISSING-OLEAN $m"; miss=1; }; done < $W/all.txt
[ $miss = 0 ] || { echo "AUDIT ABORT: missing oleans"; exit 3; }
split -l $CH -d -a 3 $W/all.txt $W/q.
QUEUE=($(ls $W/q.*))
fail=0; nrun=0; k=0
while [ ${#QUEUE[@]} -gt 0 ]; do
  f=${QUEUE[0]}; QUEUE=("${QUEUE[@]:1}")
  k=$((k+1)); c=$W/chunk$k.lean
  { echo "import Lean"; sed 's/^/import /' $f; cat $BODY; } > $c
  n=$(wc -l < $f)
  t0=$(date +%s)
  ( cd $R && $LEAN $c ) > $c.out 2>&1; rc=$?
  dt=$(( $(date +%s) - t0 ))
  if grep -q "already contains\|import .*failed\|environment already" $c.out && ! grep -q "AUDIT modules=" $c.out; then
    if [ $n -le 1 ]; then echo "chunk$k ($n mods) IMPORT ERROR, cannot split"; head -5 $c.out; fail=1; continue; fi
    h=$(( (n+1)/2 )); head -n $h $f > $f.a; tail -n +$((h+1)) $f > $f.b
    echo "chunk$k ($n mods) import clash -> split $h + $((n-h)): $(grep -o "already contains '[^']*'" $c.out | head -1)"
    QUEUE=("$f.a" "$f.b" "${QUEUE[@]}"); continue
  fi
  nrun=$((nrun+1))
  summ=$(grep -o "AUDIT modules=[0-9]* constants=[0-9]*" $c.out | head -1)
  if [ $rc -eq 0 ] && grep -q "AUDIT PASS" $c.out; then
    echo "chunk$k ($n mods) PASS rc=0 ${dt}s [$summ]"
  else
    echo "chunk$k ($n mods) FAIL rc=$rc ${dt}s [$summ]"; fail=1
    grep -E "AUDIT-HIT|AUDIT-AXIOM|AUDIT FAIL" $c.out | sed 's/^.*\(AUDIT\)/  \1/' | sort -u
    grep -q "AUDIT modules=" $c.out || head -20 $c.out
  fi
  grep -o "roots=.*" $c.out | head -1 >> $W/roots.txt
  grep -o "AUDIT-HIT [^ ]*" $c.out >> $W/hits.txt
  grep -o "AUDIT-KNOWN [^ ]*" $c.out >> $W/known.txt
  grep -o "AUDIT-STUB [^ ]*" $c.out >> $W/stubs.txt
done
echo "---"
echo "modules listed: $N, chunks run: $nrun, work dir: $W"
echo "root namespaces seen: $(sed 's/roots=//; s/[][#]//g' $W/roots.txt | tr ',' '\n' | tr -d ' ' | sort -u | tr '\n' ' ')"
[ -s $W/known.txt ] && echo "accepted KNOWN-CONDITIONAL (--allow-known): $(sort -u $W/known.txt | wc -l)"
echo "declared Spec stubs met: $(sort -u $W/stubs.txt 2>/dev/null | wc -l) (of $(grep -c '^  (`' $R/DigitSums/AuditNoSorry.lean) entries in allowed+known lists)"
if [ -s $W/hits.txt ]; then echo "distinct sorry hits: $(sort -u $W/hits.txt | wc -l)"; sort -u $W/hits.txt; fi
if [ $fail = 0 ]; then echo "AUDIT-ALL PASS"; exit 0; else echo "AUDIT-ALL FAIL"; exit 1; fi
