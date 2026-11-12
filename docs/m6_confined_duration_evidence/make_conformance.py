"""Conformance file generator (layer (i) of the statement correspondence; m6-confined-duration). Adapted from the
previous milestone's make_conformance.py. Extracts, BY SCRIPT, the statement texts [S1]-[S29] and the definition texts
[D1]-[D4] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** / **[D<n>] <name>** of section
9 of the milestone's brief (sha256 checked), checks that each [S] block is `(<statement> : Prop)`, writes the
extracted texts to brief_statements.txt, and writes a Lean file with, for each statement, `#check (<block>)` and
`example : <statement> := <theorem name>` (the bare name), each preceded by `open TurmiteLean TurmiteLean.Parity in`,
followed by the four rfl-level conformance examples of the definitions given in the brief. With --negative it writes
instead the nine Lean-level negative controls L1-L9 of the brief (each must FAIL to elaborate): L1 [S15] with
`b - a + 2 ≤` (both endpoint states, no more); L2 [S15] with the bound `L.length * 4 ^ L.length` (two headings);
L3 [S15] for the blank start only (arbitrary start field); L4 [S16] with `b - a + 1 <` (the strict bound is on
b - a); L5 [S11] with symbols equal on L only (FULL symbol fields); L6 [S21] bounding T_j (the duration, not T_j);
L7 [S21] with an inserted rotor hypothesis (no rotor hypothesis); L8 [S27] with the visited set in place of the
carrier (the reduced carrier); L9 [S24] with `n < T_j` (the closing arrival is included).
Usage: python3 -I make_conformance.py <brief.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
BRIEF_SHA = '2bb6951ba9e4192f4aabb53cc62561bd22780c76c5d11bb13f662134b2f96926'
assert hashlib.sha256(data).hexdigest() == BRIEF_SHA, 'not the milestone brief'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D%d' % k for k in range(1, 5)] + ['S%d' % k for k in range(1, 30)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 33, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)'), (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from section 9 of the brief\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % BRIEF_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new, s=None):
    s = stmt(lab) if s is None else s
    assert s.count(old) == 1, (lab, old)
    return s.replace(old, new)
SLABS = ['S%d' % k for k in range(1, 30)]
OPEN = 'open TurmiteLean TurmiteLean.Parity in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of section 9 of the brief, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    DEFX = [
        ('[D1] symbolBits: the two symbol bits',
         'example : ∀ (w : WalkerState) (x : Cell), symbolBits w x = [(w.symbols x).val, (w.symbols x).val / 2].map (· % 2) := fun _ _ => rfl'),
        ('[D2] arrivalHeadingBit: north and east 0, south and west 1',
         'example : arrivalHeadingBit Side.north = 0 ∧ arrivalHeadingBit Side.east = 0 ∧ arrivalHeadingBit Side.south = 1 ∧ arrivalHeadingBit Side.west = 1 := ⟨rfl, rfl, rfl, rfl⟩'),
        ('[D3] carrierCode: index + m * (heading bit + 2 * bit value)',
         'example : ∀ (L : List Cell) (w : WalkerState), carrierCode L w = L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w))) := fun _ _ => rfl'),
        ('[D4] CornerExcludedCarrier: a member of D that is not a corner of D',
         'example : ∀ (D : Cell → Bool) (c : Cell), CornerExcludedCarrier D c ↔ (D c = true ∧ ¬ IsCornerCell D c) := fun _ _ => Iff.rfl')]
    for label, ex in DEFX:
        lines += [f'-- {label}', OPEN, ex, '']
else:
    s15 = stmt('S15')
    l3 = sub('S15', '∀ (σ₀ : SymbolField) (a b : Nat)', '∀ (a b : Nat)')
    assert 'σ₀' in l3
    l3 = l3.replace('σ₀', 'blank')
    TJ = 'returnTime blank blank_blockAligned.finiteRotorSupport j'
    TI = 'returnTime blank blank_blockAligned.finiteRotorSupport i'
    s21 = stmt('S21')
    lhs21 = s21[s21.index(TJ + ' -'):s21.index(' < 2 * L.length')]
    assert re.fullmatch(re.escape(TJ) + r' -\s+' + re.escape(TI), lhs21), lhs21
    controls = [
        ('L1 [S15] with `b - a + 1 ≤` replaced by `b - a + 2 ≤` (both endpoint states, no more)',
         sub('S15', 'b - a + 1 ≤', 'b - a + 2 ≤'), 'confined_interval_states_le'),
        ('L2 [S15] with `2 * L.length * 4 ^ L.length` replaced by `L.length * 4 ^ L.length` (two headings)',
         sub('S15', '2 * L.length * 4 ^ L.length', 'L.length * 4 ^ L.length'), 'confined_interval_states_le'),
        ('L3 [S15] with `∀ (σ₀ : SymbolField) (a b : Nat)` replaced by `∀ (a b : Nat)` and every `σ₀` by `blank` (arbitrary start field)',
         l3, 'confined_interval_states_le'),
        ('L4 [S16] with `b - a <` replaced by `b - a + 1 <` (the strict bound is on b - a)',
         sub('S16', 'b - a <', 'b - a + 1 <'), 'confined_interval_duration_lt'),
        ('L5 [S11] with the last conjunct `(W σ₀ p).symbols = (W σ₀ q).symbols` replaced by symbols equal on L only (FULL symbol fields)',
         sub('S11', '(W σ₀ p).symbols = (W σ₀ q).symbols', '∀ (x : Cell), x ∈ L → (W σ₀ p).symbols x = (W σ₀ q).symbols x'),
         'carrierCode_eq_core_state'),
        ('L6 [S21] with the left side `T_j - T_i` replaced by `T_j` (the duration, not T_j)',
         sub('S21', lhs21, TJ), 'equal_visited_returns_duration_lt'),
        ('L7 [S21] with an inserted rotor hypothesis after the visited-set equality (no rotor hypothesis)',
         sub('S21', 'visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →',
             'visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →'),
         'equal_visited_returns_duration_lt'),
        ('L8 [S27] with `CornerExcludedCarrier (visitedIter i blank emptyVisited) x` replaced by `visitedIter i blank emptyVisited x = true` (the reduced carrier)',
         sub('S27', 'CornerExcludedCarrier (visitedIter i blank emptyVisited) x', 'visitedIter i blank emptyVisited x = true'),
         'corner_excluded_duration_lt'),
        ('L9 [S24] with `n ≤ T_j` replaced by `n < T_j` (the closing arrival is included)',
         sub('S24', 'n ≤ ' + TJ, 'n < ' + TJ), 'collision_head_mem_carrier'),
    ]
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines))
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
