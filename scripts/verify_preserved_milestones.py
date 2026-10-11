"""Check earlier milestone signatures and dependencies against the pre-C2 baseline."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
docs = root / 'docs'


def signatures(path):
    blocks = {}
    name = None
    for line in path.read_text().splitlines():
        start = re.match(r'^@?(TurmiteLean\.[\w.]+)\s*:', line)
        if start:
            name = start.group(1)
            assert name not in blocks, name
            blocks[name] = [line]
        else:
            assert name is not None, (path, line)
            blocks[name].append(line)
    return {name: '\n'.join(lines) for name, lines in blocks.items()}


old = signatures(docs / 'milestone_C2_baseline_theorem_statements.txt')
current = signatures(docs / 'theorem_statements.txt')
for name, statement in old.items():
    assert current.get(name) == statement, f'Changed or missing prior signature: {name}'

old_audit = (docs / 'milestone_C2_baseline_kernel_audit.txt').read_text().splitlines()
current_audit = set((docs / 'kernel_axiom_audit.txt').read_text().splitlines())
for dependency in old_audit:
    assert dependency in current_audit, f'Changed or missing prior dependency: {dependency}'

print(f'Preserved all {len(old)} baseline named signatures and {len(old_audit)} kernel dependency records.')
