#!/bin/sh
# Parity-certificate and one-lap realisation verification (EVIDENCE selects the output directory): builds the root library and the Parity sub-root, compiles each
# Parity module, writes the kernel dependency audit and the theorem signatures as evidence, scans the new
# sources for proof placeholders, and runs the existing preserved-milestone check. Nothing outside
# turmite-lean is read or written.
set -eu
cd "$(dirname "$0")/.."
EVIDENCE="${EVIDENCE:-docs/parity_certificate_evidence}"
mkdir -p "$EVIDENCE"
{
  lean --version
  lake --version
} > "$EVIDENCE/toolchain.txt"
lake build
lake build TurmiteLean.Parity.All
for module in Symbols Certificate Lap Propagation Transport Decision Walker Itinerary Realisation All; do
  lake env lean "TurmiteLean/Parity/$module.lean"
  echo "Compiled TurmiteLean/Parity/$module.lean"
done
python3 scripts/parity/generate_parity_statement_checks.py
lake env lean scripts/parity/KernelAudit.lean > "$EVIDENCE/kernel_axiom_audit.txt"
lake env lean scripts/parity/TheoremStatements.lean > "$EVIDENCE/theorem_statements.txt"
EVIDENCE="$EVIDENCE" python3 - <<'PY'
from pathlib import Path
import re
sources = [*Path('TurmiteLean/Parity').glob('*.lean'), *Path('scripts/parity').glob('*.lean')]
for path in sources:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        # The audit script names the forbidden tokens in order to reject them.
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
import os
audit = Path(os.environ.get('EVIDENCE', 'docs/parity_certificate_evidence') + '/kernel_axiom_audit.txt').read_text()
lines = audit.splitlines()
assert lines, 'Empty kernel dependency audit'
for line in lines:
    assert re.match(r"^'TurmiteLean\.Parity\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
print(f'Proof-source scan passed for {len(sources)} Lean files.')
print(f'Kernel dependency audit passed for {len(lines)} parity-certificate declarations.')
print('Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.')
PY
python3 scripts/verify_preserved_milestones.py
lake build
echo "verify_parity: PASS"
