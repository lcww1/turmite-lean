#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=1
lean --version
lake build
for part in "DWalk DPorts DRows DPeriod DScheme DCounters Families" "DCyclic DOrders DSigns DChoiceData" "DChecks" "DDistinguish DEnc DRealize Multiplicity"; do
  lake env leanchecker $part
  echo "PASS $part"
done
