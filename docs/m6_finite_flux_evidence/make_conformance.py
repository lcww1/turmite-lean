"""Conformance file generator of the m6-finite-flux milestone. Adapted from the previous milestone's
make_conformance.py (docs/m6_confined_duration_evidence/). Extracts, BY SCRIPT, the statement texts [S1]-[S51] and
the definition texts [D1]-[D4] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of section 9 of the milestone's brief (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each
statement, `#check (<block>)` and `example : <statement> := <theorem name>` (the bare name), each preceded by
`open TurmiteLean TurmiteLean.Parity in`, followed by the four rfl-level conformance examples of the definitions
given in the brief. With --negative it writes instead the eleven Lean-level negative controls N1-N11 of the brief
(each must FAIL to elaborate): N1 [S15] without the upper boundary term; N2 [S15] with (-1 : Int) ^ (L - 1);
N3 [S15] with an inserted hypothesis 0 < L; N4 [S16] with east edges in place of west edges; N5 [S20] modulo 2;
N6 [S23] for a visited cell; N7 [S33] without the lower-boundary hypothesis; N8 [S35] with MaximalRowRun;
N9 [S38] with the value k + 1; N10 [S40] without j ≠ 0; N11 [S51] modulo 8.
Usage: python3 -I make_conformance.py <brief.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
BRIEF_SHA = 'c9ccc8dcd3ae67302d5ca5d965aa5cf32468af20d426113c917d2db2f5e06c3c'
assert hashlib.sha256(data).hexdigest() == BRIEF_SHA, 'not the milestone brief'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1', 'D2'] + ['S%d' % k for k in range(1, 35)] + ['D3', 'D4'] + ['S%d' % k for k in range(35, 52)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 55, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)'), (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' ') or blk.startswith('noncomputable def ' + name + ' '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from section 9 of the brief\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % BRIEF_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new, count=1, s=None):
    s = stmt(lab) if s is None else s
    assert s.count(old) == count, (lab, old, s.count(old))
    return s.replace(old, new)
SLABS = ['S%d' % k for k in range(1, 52)]
OPEN = 'open TurmiteLean TurmiteLean.Parity in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of section 9 of the brief, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    DEFX = [
        ('[D1] alternatingSum: the finite sum over List.range',
         'example : ∀ (L : Nat) (f : Nat → Int), alternatingSum L f = ((List.range L).map fun a => (-1 : Int) ^ a * f a).sum := fun _ _ => rfl'),
        ('[D2] blankVisitTotal: the finite sum over List.range',
         'example : ∀ (k : Nat) (c : Cell), blankVisitTotal k c = ((List.range k).map fun m => visitCount (lapIter m blank) c).sum := fun _ _ => rfl'),
        ('[D3] MaximalColumnRun: the run cells in D, the two bounding cells not',
         'example : ∀ (D : Cell → Bool) (j y₀ : Int) (L : Nat), MaximalColumnRun D j y₀ L ↔ ((∀ a : Nat, a < L → D (j, y₀ + (a : Int)) = true) ∧ D (j, y₀ - 1) = false ∧ D (j, y₀ + (L : Int)) = false) := fun _ _ _ _ => Iff.rfl'),
        ('[D4] MaximalRowRun: the run cells in D, the two bounding cells not',
         'example : ∀ (D : Cell → Bool) (x₀ y : Int) (L : Nat), MaximalRowRun D x₀ y L ↔ ((∀ a : Nat, a < L → D (x₀ + (a : Int), y) = true) ∧ D (x₀ - 1, y) = false ∧ D (x₀ + (L : Int), y) = false) := fun _ _ _ _ => Iff.rfl')]
    for label, ex in DEFX:
        lines += [f'-- {label}', OPEN, ex, '']
else:
    upper15 = ' - (-1 : Int) ^ L * (countersIter k blank zeroCounters ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int)'
    controls = [
        ('N1 [S15] with the upper boundary term `- (-1 : Int) ^ L * (… ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int)` deleted',
         sub('S15', upper15, ''), 'column_visit_flux'),
        ('N2 [S15] with `(-1 : Int) ^ L` replaced by `(-1 : Int) ^ (L - 1)`',
         sub('S15', '(-1 : Int) ^ L', '(-1 : Int) ^ (L - 1)'), 'column_visit_flux'),
        ('N3 [S15] with an inserted hypothesis `0 < L →` after the binders',
         sub('S15', '∀ (k L : Nat) (j y₀ : Int), ', '∀ (k L : Nat) (j y₀ : Int), 0 < L → '), 'column_visit_flux'),
        ('N4 [S16] with both `Side.west` replaced by `Side.east`',
         sub('S16', 'Side.west', 'Side.east', count=2), 'row_visit_flux'),
        ('N5 [S20] with both `% 4` replaced by `% 2`',
         sub('S20', '% 4', '% 2', count=2), 'column_symbol_flux_emod_four'),
        ('N6 [S23] with `= false →` replaced by `= true →`',
         sub('S23', '= false →', '= true →'), 'blank_unvisited_counters_zero'),
        ('N7 [S33] with the lower-boundary hypothesis `visitedIter k blank emptyVisited (j, y₀ - 1) = false →` deleted',
         sub('S33', 'visitedIter k blank emptyVisited (j, y₀ - 1) = false → ', ''), 'column_interval_symbol_balance'),
        ('N8 [S35] with `MaximalColumnRun` replaced by `MaximalRowRun`',
         sub('S35', 'MaximalColumnRun', 'MaximalRowRun'), 'column_run_symbol_balance'),
        ('N9 [S38] with `= (k : Int)` replaced by `= ((k + 1 : Nat) : Int)`',
         sub('S38', '= (k : Int)', '= ((k + 1 : Nat) : Int)'), 'axis_column_visit_flux'),
        ('N10 [S40] with the hypothesis `j ≠ 0 →` deleted',
         sub('S40', 'j ≠ 0 → ', ''), 'even_column_visit_flux_zero'),
        ('N11 [S51] with both `% 4` replaced by `% 8`',
         sub('S51', '% 4', '% 8', count=2), 'return_visitTotal_emod_four_eq_departureCount'),
    ]
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
