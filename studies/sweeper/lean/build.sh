#!/bin/sh
# Run in a fresh working copy of sweeper/lean with Lean 4.35.0 on PATH.
set -eu
"${PYTHON:-python3}" ../fetch_model.py
lean --version
lake build
modules="Exclusion RecordJoins Coupling Transfer Live Ages Boundary Early Tape TapeProof Compute Seed Measures Affine Generated Piecewise Shapes Slots Results Words Stage CycleWord Letters Schedule Indexing Rows Bounds Order Entrance Ends TimeMap Scan Recover0 Recover1 Recover2 Trace Ledger Exact SetWalk Chain Halo Replay Params Sites Edges Stripes Strips Seams ReplayA0 ReplayA1 ReplayA2 ReplayB0 ReplayB1 ReplayB2 ReplayC0 ReplayC1 ReplayC2 ReplayD0 ReplayD1 ReplayD2 ReplayU0 ReplayU1 ReplayU2 Packages Traversals Infinity SharpCycle MainProof LastCarry"
for m in $modules;do
  echo "Checking $m.lean"
  lake env lean -s 262144 -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
for m in Export Windows Tiles;do lake env lean "$m.lean";done
echo "Rechecking declarations from the compiled modules"
lake env leanchecker $modules
echo "LEAN REPLAY PASSED"
