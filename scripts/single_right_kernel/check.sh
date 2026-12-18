#!/bin/sh
# Run proofs serially by module by default to constrain peak RAM.
set -eu
cd "$(dirname "$0")/../.."
prefix=TurmiteLean.Highways.SingleRight
scripts=scripts/single_right_kernel
case ${1:-small} in
  small)
    lake build "$prefix.Blank13"
    lake env leanchecker --verbose "$prefix.Replay.L13" "$prefix.Blank13"
    ;;
  counterexample|all)
    for i in 0 1 2 3 4; do
      lake build "$prefix.Replay.L65P$i"
    done
    lake build "$prefix.Blank65"
    lake env lean "$scripts/Counterexample.lean"
    if [ "$1" = all ]; then
      for n in 13 76 107 108; do
        lake build "$prefix.Blank$n"
      done
      lake env lean "$scripts/Audit.lean"
    fi
    ;;
  replay)
    # Run after 'all' for a second full check of all generated proofs.
    for m in KernelMachine KernelChunks PackedRows Sweep GridSound Observe \
      Replay.L13 Replay.L65P0 Replay.L65P1 Replay.L65P2 Replay.L65P3 Replay.L65P4 \
      Replay.L76 Replay.L107 Replay.L108 Blank13 Blank65 Blank76 Blank107 Blank108; do
      lake env leanchecker --verbose "$prefix.$m"
    done
    ;;
  *) echo 'Select small, counterexample, all or replay.' >&2; exit 2 ;;
esac
