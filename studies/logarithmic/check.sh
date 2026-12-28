#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
lean --version
lake build
lake env leanchecker --verbose Search Root0 Root1 Check Debit Plane Traffic Upper Raw Reduce Visible Packed Geometry Debt Entry Stay Blocks Runs Main Order Atlas Transfer Certificate Ledger
