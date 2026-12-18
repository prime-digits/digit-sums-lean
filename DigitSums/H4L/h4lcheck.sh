#!/bin/zsh
# Q10117: compile one H4L node file (development loop). Writes its .olean to the Q10117 output folder
# (never into the shared .lake build). Imports of DigitSums.H4.* resolve to the Q8010 oleans; the
# from-scratch gate is notes/exchange/out/claude/Q10117/check.sh.
# Usage (from lean/DigitSums): DigitSums/H4L/h4lcheck.sh <Node> [max]
set -e
NODE=$1; MAX=${2:-40m}
ROOT=~/prime-digit-sums/lean/DigitSums
OL=~/prime-digit-sums/notes/exchange/out/claude/Q10117/olean
OLD=~/prime-digit-sums/notes/exchange/out/claude/Q8010/olean
mkdir -p $OL/DigitSums/H4L
cd $ROOT
LP=$(lake env printenv LEAN_PATH)
exec jobrun --max $MAX --pool lean --slots 3 --label h4l-$NODE -- env LEAN_PATH="$OL:$OLD:$LP" \
  lean -o $OL/DigitSums/H4L/$NODE.olean -i $OL/DigitSums/H4L/$NODE.ilean DigitSums/H4L/$NODE.lean
