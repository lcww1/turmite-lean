#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lean --version
lake --version
lake build
for module in Matching AlternatingGraph OrbitCorrespondence FiniteCycles Examples \
  FiniteCardinality Lattice TruchetTiles TilingConnectivity ExchangedCells \
  SegmentExtraction GeometricSkeleton GeometricExamples \
  ReconstructionConnectivity ReconstructionBijection UnaffectedComponents ReconstructionExamples \
  BoundingBox SegmentGeometry ExchangedArcGeometry GeometricSupport \
  BoundingBoxReconstruction BoundingBoxExamples BoundingBoxCounterexamples \
  SequentialRepairing ComponentCardinality TruchetOrientation LocalSurgery \
  AffectedPartition JoinSplitIdentity SurgeryComputation JoinSplitExamples Basic; do
  lake env lean "TurmiteLean/$module.lean"
  echo "Compiled TurmiteLean/$module.lean"
done
lake env lean TurmiteLean.lean
python3 scripts/generate_statement_checks.py
lake env lean scripts/KernelAudit.lean > docs/kernel_axiom_audit.txt
lake env lean scripts/TheoremStatements.lean > docs/theorem_statements.txt
python3 - <<'PY'
from pathlib import Path
import re
sources = [Path('TurmiteLean.lean'), *Path('TurmiteLean').glob('*.lean'),
           *Path('scripts').glob('*.lean')]
for path in sources:
    # These project files deliberately contain none of the forbidden tokens,
    # even in comments. Kernel dependency auditing is the stronger check.
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',
                         path.read_text()), path
audit = Path('docs/kernel_axiom_audit.txt').read_text()
assert audit.splitlines(), 'Empty kernel dependency audit'
for line in audit.splitlines():
    # A Lean identifier may end in a prime, for example WalkerState.ext'.
    assert re.match(r"^'TurmiteLean\.\S+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
print(f'Proof-source scan passed for {len(sources)} Lean files.')
print(f'Kernel dependency audit passed for {len(audit.splitlines())} declarations.')
print('Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.')
PY
python3 scripts/verify_preserved_milestones.py
lake build
