#!/bin/sh
# The focused driver for the plateau slide-failure declarations: the new modules TurmiteLean.Highways.
# PlateauSlideFailure.MaskArcs and .SlideFailure of the M2 milestone of 2026-12-01, which formalise F2 and F3 of section
# B9 of docs/m2_verifier_repair_terminal_contact_report.md.
#
# Run it from the repository root:
#   EVIDENCE=<destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh
# The destination must not exist and its parent must be an existing directory. The script creates the destination with
# mkdir WITHOUT -p: an existing entry of any kind (a file, a directory, a link, a spelling that the volume folds onto an
# existing name) makes it stop with status 2 before anything is written. A destination created by a run that later
# fails stays as it is; a rerun needs a new destination.
#
# What it does, in this order: (i) refuses (status 2, a message on standard error, nothing created) unless EVIDENCE is
# set and non-empty, the working directory holds lakefile.toml and lean-toolchain, and the destination's parent is an
# existing directory; (ii) creates the destination; (iii) checks that lean-toolchain reads leanprover/lean4:v4.34.1 and
# writes `lake env lean --version` to toolchain.txt, which must report version 4.34.1; (iv) builds the two new modules
# explicitly with lake; (v) compiles every *.lean file of TurmiteLean/Highways/PlateauSlideFailure, in sorted order,
# with `lake env lean`; (vi) scans those module sources and the two Lean driver files of this directory for forbidden
# tokens and for declarations other than theorems (check_outputs.py scan); (vii) runs the kernel audit KernelAudit.lean,
# which writes the identity stream and the declarations table and prints the transcript; (viii) captures the signatures
# of the three public theorems (TheoremStatements.lean); (ix) checks the four outputs (check_outputs.py check, W1 to
# W11; W11 compares the captured signatures with expected_theorem_statements.txt, kept beside the checker); (x) prints
# `verify_plateau_slide_failure: PASS`. Any failing step ends the script with a non-zero status before PASS. The
# destination then holds exactly five files: toolchain.txt and the four plateau_slide_failure_* files.
#
# What it establishes: with the pinned toolchain the two new modules build and compile; their sources hold no forbidden
# token, no attribute and no declaration other than theorems; every constant whose defining module lies under
# TurmiteLean/Highways/PlateauSlideFailure (private and generated auxiliary constants included) is a theorem or a
# definition that depends on no axiom-level declaration other than propext, Classical.choice and Quot.sound; the public
# surface is exactly the three theorems returnMask_arcs_before_firstSinglePass, two_step_slide_fails_iff and
# two_step_slide_fails_iff_of_lt, in the sense that the module sources declare no public theorem other than these three
# (the scan) and every other audited constant is private or carries a generated-auxiliary name <theorem>._proof_<i>_<j>
# (check_outputs.py check, W9, a test of the name's shape); and the captured signatures of the three equal, byte for
# byte, the expected text kept beside the driver in expected_theorem_statements.txt (W11).
# What it does NOT establish: it audits the new declarations only. The inherited stages (the existing modules and their
# audits) are the accepted verifier's, scripts/verify_parity.sh, which this script does not call, source or read. The
# Lean traversal and the checker read the same environment and the same toolchain, so they are not independent of each
# other; an independent check is the separate exporter and nanoda audit. It says nothing about the mathematics beyond
# what the kernel accepted.
#
# It writes nothing in the repository outside the destination except what `lake build` writes under .lake/ (ignored by
# git), and it regenerates no source file.
set -eu

if [ -z "${EVIDENCE:-}" ]; then
  echo "verify_plateau_slide_failure: EVIDENCE must name a destination that does not exist yet" >&2
  exit 2
fi
if [ ! -f lakefile.toml ] || [ ! -f lean-toolchain ]; then
  echo "verify_plateau_slide_failure: run it from the repository root (lakefile.toml and lean-toolchain are not here)" >&2
  exit 2
fi
parent=$(dirname -- "$EVIDENCE")
if [ ! -d "$parent" ]; then
  echo "verify_plateau_slide_failure: the parent of the destination is not an existing directory: $parent" >&2
  exit 2
fi
if ! mkdir "$EVIDENCE"; then
  echo "verify_plateau_slide_failure: the destination exists already or cannot be created (a rerun needs a new destination): $EVIDENCE" >&2
  exit 2
fi

toolchain=$(cat lean-toolchain)
if [ "$toolchain" != "leanprover/lean4:v4.34.1" ]; then
  echo "verify_plateau_slide_failure: lean-toolchain does not read leanprover/lean4:v4.34.1: $toolchain" >&2
  exit 1
fi
lake env lean --version > "$EVIDENCE/toolchain.txt"
if ! grep -Eq 'version 4\.34\.1([^0-9]|$)' "$EVIDENCE/toolchain.txt"; then
  echo "verify_plateau_slide_failure: $EVIDENCE/toolchain.txt does not report version 4.34.1" >&2
  exit 1
fi

lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs TurmiteLean.Highways.PlateauSlideFailure.SlideFailure

set --
for file in TurmiteLean/Highways/PlateauSlideFailure/*.lean; do
  if [ ! -f "$file" ]; then
    echo "verify_plateau_slide_failure: no module file under TurmiteLean/Highways/PlateauSlideFailure" >&2
    exit 1
  fi
  lake env lean "$file"
  echo "Compiled $file"
  set -- "$@" "$file"
done

python3 -I scripts/plateau_slide_failure/check_outputs.py scan --module "$@" \
  --driver scripts/plateau_slide_failure/KernelAudit.lean scripts/plateau_slide_failure/TheoremStatements.lean

TURMITE_LEAN_KERNEL_IDENTITIES="$EVIDENCE/plateau_slide_failure_kernel_identities.txt" \
TURMITE_LEAN_KERNEL_DECLARATIONS="$EVIDENCE/plateau_slide_failure_kernel_declarations.txt" \
  lake env lean scripts/plateau_slide_failure/KernelAudit.lean > "$EVIDENCE/plateau_slide_failure_kernel_axiom_audit.txt"
lake env lean scripts/plateau_slide_failure/TheoremStatements.lean > "$EVIDENCE/plateau_slide_failure_theorem_statements.txt"

python3 -I scripts/plateau_slide_failure/check_outputs.py check "$EVIDENCE" TurmiteLean/Highways/PlateauSlideFailure
echo "verify_plateau_slide_failure: PASS"
