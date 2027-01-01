#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/nine.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp generate.py families.py frontier.py Core.lean Proof.lean Balance.lean Closing.lean Extra.lean ExtraProof.lean Examples.lean Weighted.lean Sharp.lean Cards.lean Individual.lean Ten.lean lean-toolchain lakefile.toml "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE LEAN_PATH
python3 -B generate.py >counts.log
python3 -B families.py >families.log
python3 -B frontier.py >frontier.log
for f in counts.log families.log frontier.log *.lean;do cmp "$f" "$src/$f";done
echo "Compared $(ls *.lean | wc -l | tr -d ' ') Lean sources"
case "${1:-clean}" in
   clean) ;;
   reuse) cd "$src" ;;
   tables) exit 0 ;;
   *) exit 2 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-8}
lean --version
lake build >"$tmp/recheck.log" 2>&1 || { tail -70 "$tmp/recheck.log";exit 1; }
cat "$tmp/recheck.log"
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler' "$tmp/recheck.log"; then exit 1; fi
for thm in neighbors eightOfNine doubleCenter thirteen noMatch sharp45 sharp53 optimalWeights optimalGap individual sixth nineOfTen impossible;do
    grep -q "Nine.$thm.*Quot.sound" "$tmp/recheck.log"
done
