#!/bin/zsh
# Q8010: compile one H4 node file, writing its .olean to the Q8010 output folder
# (never into the shared .lake build), so later H4 files can `import DigitSums.H4.<Node>`.
# Usage: DigitSums/H4/h4check.sh <Node>      (run from lean/DigitSums)
# Goes through jobrun (heavy pool: at most 4 machine-wide, extras queue).
set -e
NODE=$1
ROOT=~/prime-digit-sums/lean/DigitSums
OL=~/prime-digit-sums/notes/exchange/out/claude/Q8010/olean
mkdir -p $OL/DigitSums/H4
cd $ROOT
LP=$(lake env printenv LEAN_PATH)
exec jobrun --max 30m --label h4lean-$NODE -- env LEAN_PATH="$OL:$LP" \
  lean -o $OL/DigitSums/H4/$NODE.olean -i $OL/DigitSums/H4/$NODE.ilean DigitSums/H4/$NODE.lean
