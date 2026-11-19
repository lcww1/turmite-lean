"""Conformance and control-file generator of the m6-stage13-residual-components milestone. Adapted by this milestone's
agent from docs/m6_stage11_residual_components_evidence/make_conformance.py. Extracts, BY SCRIPT, the statement texts
[S1]-[S44] and the definition texts [D1]-[D8] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>**
/ **[D<n>] <name>** of the fixed statements file statements_s13.md (sha256 checked; the only file it reads), checks that
each [S] block is `(<statement> : Prop)` and each [D] block is `def <name> : <type> := <body>`, and writes the extracted
texts to brief_statements.txt. Modes:
  default            the conformance file: for each statement (label order) `#check <block>` and
                     `example : <statement> := <theorem name>` (the bare name), each preceded by
                     `open TurmiteLean TurmiteLean.Parity Classical in`; then, for each definition (all eight are
                     constants), the sealed note's form `example : <name> = (<body> : <type>) := rfl`; then
                     `#check (<type> : Type)` for each definition (read by the scope scan, check (d));
  --negative <dir>   the 32 Lean-level rejected-proof controls K01-K32 of the sealed note (N3), each ALONE in a file
                     <dir>/K<nn>.lean with the two diagnostics options before it; each must FAIL to elaborate; each mutated
                     statement is derived from its fixed block by one asserted replacement that touches no stage index and
                     no lap;
  --companions <f>   the companion file (kind (ii)): the refutations of K01-K14, K16-K25, K27-K32 and the proof of K15
                     (its mutated statement is true); K26 has no companion. Each mutated statement is the same text as in
                     its control, derived by the same replacement.
Every control and companion is preceded by a marker line `-- [<label>] from [S<n>]` (read by the scope scan, rule (f4)).
The TEXT of every control file is scanned by scope_scan.py (item (f)) BEFORE it is compiled.
Usage: python3 -I make_conformance.py <statements_s13.md> <out .lean> <brief_statements.txt> [--negative <dir>]
       [--companions <file>]"""
import sys, re, hashlib, os
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
rest = sys.argv[4:]
negdir = rest[rest.index('--negative') + 1] if '--negative' in rest else None
compf = rest[rest.index('--companions') + 1] if '--companions' in rest else None
print('opened:', src)
data = open(src, 'rb').read()
STATEMENTS_SHA = 'ad860db981637475fb4f5c09dd3839430ef39d7753c58250ba7384eb6bb7c5e9'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == (['D%d' % k for k in range(1, 5)] + ['S%d' % k for k in range(1, 13)] + ['D5', 'D6', 'D7'] +
                  ['S%d' % k for k in range(13, 29)] + ['D8'] + ['S%d' % k for k in range(29, 45)]), labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 52, 'duplicate block'
DEFPARTS = {}
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        m = re.fullmatch(r'def ' + re.escape(name) + r' : (.+?) := (.+)', blk)
        assert m and '\n' not in blk, lab
        DEFPARTS[lab] = (m.group(1), m.group(2))
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from the fixed statements file statements_s13.md\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % STATEMENTS_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new, count=1):
    s = stmt(lab)
    assert s.count(old) == count, (lab, old, s.count(old))
    return s.replace(old, new)
def numerals(s):
    return [m.group(2) for m in re.finditer(r"(?<![\w'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d+)", s)]
def lapsym(s):
    return [m.group(1) for m in re.finditer(r"(?<![\w'])lapSymbols ((?:\([^()]*\))|[\w.']+)", s)]
SLABS = ['S%d' % k for k in range(1, 45)]
DLABS = ['D%d' % k for k in range(1, 9)]
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
L02, LM2 = 'loopHalfEdges (0, 2)', 'loopHalfEdges (0, -2)'
CONTROLS = [
    ('K01', 'S41', '`stage13Candidate` replaced by `axisEdge`', sub('S41', 'stage13Candidate', 'axisEdge')),
    ('K02', 'S43', '`loopHalfEdges (0, 2)` replaced by `loopHalfEdges (0, -2)`', sub('S43', L02, LM2)),
    ('K03', 'S2', '`= blankStage12` replaced by `= blankStage11`', sub('S2', '= blankStage12', '= blankStage11')),
    ('K04', 'S7', '`= blankStage13` replaced by `= blankStage12`', sub('S7', '= blankStage13', '= blankStage12')),
    ('K05', 'S30', '`= blankStage14` replaced by `= blankStage13`', sub('S30', '= blankStage14', '= blankStage13')),
    ('K06', 'S12', '` ∨ x ∈ blankLap10Trace.map HalfEdge.cell` deleted', sub('S12', ' ∨ x ∈ blankLap10Trace.map HalfEdge.cell', '')),
    ('K07', 'S13', '` ∨ x ∈ blankOne12` deleted', sub('S13', ' ∨ x ∈ blankOne12', '')),
    ('K08', 'S14', '`x ∈ blankCore` replaced by `x ∈ blankEast`', sub('S14', 'x ∈ blankCore', 'x ∈ blankEast')),
    ('K09', 'S34', '`x ∈ blankEast` replaced by `x ∈ blankCore`', sub('S34', 'x ∈ blankEast', 'x ∈ blankCore')),
    ('K10', 'S15', '`x ∈ blankOne12` replaced by `x ∈ blankCore`', sub('S15', 'x ∈ blankOne12', 'x ∈ blankCore')),
    ('K11', 'S16', '`x ∈ stage13Corners` replaced by `x ∈ blankCore`', sub('S16', 'x ∈ stage13Corners', 'x ∈ blankCore')),
    ('K12', 'S17', '`loopHalfEdges (0, 2)` replaced by `loopHalfEdges (0, -2)`', sub('S17', L02, LM2)),
    ('K13', 'S20', '`¬ MeetsLine` replaced by `MeetsLine`', sub('S20', '¬ MeetsLine', 'MeetsLine')),
    ('K14', 'S21', '`AboveLine q` replaced by `OnMirrorLine q`', sub('S21', 'AboveLine q', 'OnMirrorLine q')),
    ('K15', 'S21', '`AboveLine q` replaced by `¬ OnMirrorLine q`', sub('S21', 'AboveLine q', '¬ OnMirrorLine q')),
    ('K16', 'S22', '`= 1` replaced by `= 0`', sub('S22', '= 1', '= 0')),
    ('K17', 'S23', '`¬ IsCornerCell` replaced by `IsCornerCell`', sub('S23', '¬ IsCornerCell', 'IsCornerCell')),
    ('K18', 'S28', '`p ∈ loopHalfEdges (0, 2)` replaced by `p ∈ loopHalfEdges (0, -2)`', sub('S28', 'p ∈ ' + L02, 'p ∈ ' + LM2)),
    ('K19', 'S27', '`w.2 < 0 ∨ ` deleted', sub('S27', 'w.2 < 0 ∨ ', '')),
    ('K20', 'S33', '`x ∈ blankEast` replaced by `x ∈ blankCore`', sub('S33', 'x ∈ blankEast', 'x ∈ blankCore')),
    ('K21', 'S31', '`blankEastTrace` replaced by `blankCoreTrace`', sub('S31', 'blankEastTrace', 'blankCoreTrace')),
    ('K22', 'S35', '`¬ AttachedAt` replaced by `AttachedAt`', sub('S35', '¬ AttachedAt', 'AttachedAt')),
    ('K23', 'S36', '`¬ CompanionCell` replaced by `CompanionCell`', sub('S36', '¬ CompanionCell', 'CompanionCell')),
    ('K24', 'S37', '`¬ GammaCell` replaced by `GammaCell`', sub('S37', '¬ GammaCell', 'GammaCell')),
    ('K25', 'S44', '`13 ≤ r` replaced by `15 ≤ r`', sub('S44', '13 ≤ r', '15 ≤ r')),
    ('K26', 'S44', '`13 ≤ r` replaced by `r ≤ 13`', sub('S44', '13 ≤ r', 'r ≤ 13')),
    ('K27', 'S8', '`blankCoreTrace` replaced by `blankEastTrace`', sub('S8', 'blankCoreTrace', 'blankEastTrace')),
    ('K28', 'S5', '`x ∈ blankCore` replaced by `x ∈ blankEast`', sub('S5', 'x ∈ blankCore', 'x ∈ blankEast')),
    ('K29', 'S6', '`= blankStage13` replaced by `= blankStage12`', sub('S6', '= blankStage13', '= blankStage12')),
    ('K30', 'S29', '`= blankStage14` replaced by `= blankStage13`', sub('S29', '= blankStage14', '= blankStage13')),
    ('K31', 'S1', '`= blankStage12` replaced by `= blankStage11`', sub('S1', '= blankStage12', '= blankStage11')),
    ('K32', 'S9', '`lap.length = 4` replaced by `lap.length = 20`', sub('S9', 'lap.length = 4', 'lap.length = 20')),
]
assert len(CONTROLS) == 32
for k, lab, what, s in CONTROLS:
    assert numerals(s) == numerals(stmt(lab)), (k, 'a stage index was mutated')
    assert all(int(x) <= 14 for x in numerals(s)), (k, s)
    assert lapsym(s) == lapsym(stmt(lab)), (k, 'a lap was mutated')
    assert 'lapSymbols blankStage14' not in s and 'lapSymbols (lapIter 14' not in s and 'lapVisited' not in s, (k, s)
MUT = {k: s for k, _, _, s in CONTROLS}
FROM = {k: lab for k, lab, _, _ in CONTROLS}
NAME = {k: blocks[lab][0] for k, lab, _, _ in CONTROLS}
lines = ['import TurmiteLean.Parity.All', '']
if negdir is None and compf is None:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of the fixed statements file, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    for lab in DLABS:
        name, blk = blocks[lab]
        typ, body = DEFPARTS[lab]
        lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN,
                  f'example : {name} = ({body} : {typ}) := rfl', '']
    for lab in DLABS:
        name, blk = blocks[lab]
        typ, body = DEFPARTS[lab]
        lines += [f'-- [{lab}] {name}: the declared type of its block', OPEN, f'#check ({typ} : Type)', '']
    open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print('wrote', out, 'from', len(blocks), 'extracted blocks')
if negdir is not None:
    os.makedirs(negdir, exist_ok=False)
    for k, lab, what, s in CONTROLS:
        name = blocks[lab][0]
        body = ['import TurmiteLean.Parity.All', '',
                f'-- [{k}] from [{lab}]: {what}; the offered theorem {name} must NOT be accepted for it', OPEN,
                'set_option diagnostics true in', 'set_option diagnostics.threshold 0 in',
                f'example : {s} := {name}', '']
        open(os.path.join(negdir, k + '.lean'), 'w', encoding='utf-8').write('\n'.join(body))
    print('wrote the 32 rejected-proof controls into', negdir)
if compf is not None:
    R = lambda k: '¬ (' + MUT[k] + ')'
    C = [
        ('K01', 'refuted by [S43] at axisEdge, which is not on the loop (a closed fact)', R('K01'),
         ['fun h => absurd ((blankResidualOccurrence_thirteen_iff axisEdge).mp h) (by decide)']),
        ('K02', 'refuted at stage13Candidate: an occurrence ([S41]) not on the mirror-image loop', R('K02'),
         ['fun h => absurd ((h stage13Candidate).mp blankResidualOccurrence_thirteen) (by decide)']),
        ('K03', 'refuted at the cell (0, 0)', R('K03'),
         ['fun h => absurd (congrFun (lapIter_twelve_blank.symm.trans h) (0, 0)) (by decide)']),
        ('K04', 'refuted at the cell (0, 0)', R('K04'),
         ['fun h => absurd (congrFun (lapIter_thirteen_blank.symm.trans h) (0, 0)) (by decide)']),
        ('K05', 'refuted at the cell (0, 0)', R('K05'),
         ['fun h => absurd (congrFun (lapIter_fourteen_blank.symm.trans h) (0, 0)) (by decide)']),
        ('K06', 'refuted at (2, 2): visited (a cell of lap 10), not in the core or the ring', R('K06'),
         ['fun h => absurd ((h (2, 2)).mp ((visitedIter_thirteen_blank (2, 2)).mpr (Or.inr (Or.inr (by decide)))))',
          '  (by decide)']),
        ('K07', 'refuted at (0, 2): odd, in blankOne12, not in the core', R('K07'),
         ['fun h => absurd ((h (0, 2)).mp ((stage13_odd_iff (0, 2)).mpr (Or.inr (by decide)))) (by decide)']),
        ('K08', 'refuted at (1, 0): in blankEast, not a cell of Gamma_13', R('K08'),
         ['fun h => absurd ((gammaCell_stage13_iff (1, 0)).mp ((h (1, 0)).mpr (by decide))) (by decide)']),
        ('K09', 'refuted at (1, 0): a cell of Gamma_14, not in the core', R('K09'),
         ['fun h => absurd ((h (1, 0)).mp ((gammaCell_stage14_iff (1, 0)).mpr (by decide))) (by decide)']),
        ('K10', 'refuted at (0, 0): in the core, but a cell of Gamma_13', R('K10'),
         ['fun h => ((h (0, 0)).mpr (by decide)).2 ((gammaCell_stage13_iff (0, 0)).mpr (by decide))']),
        ('K11', 'refuted at (0, 0): in the core, not a corner', R('K11'),
         ['fun h => absurd ((isCornerCell_stage13_iff (0, 0)).mp ((h (0, 0)).mpr (by decide))) (by decide)']),
        ('K12', 'refuted at stage13Candidate itself: on its own component, not on the mirror-image loop', R('K12'),
         ['fun h => absurd ((h stage13Candidate).mp (.refl _)) (by decide)']),
        ('K13', 'refuted by [S20] itself', R('K13'), ['stage13_candidate_not_meetsLine']),
        ('K14', 'refuted at the candidate\'s own half-edge: its midpoint is not on the line', R('K14'),
         ['fun h => absurd (h stage13Candidate (.refl _)) (by decide : ¬ (midpoint stage13Candidate).2 = -1)']),
        ('K15', 'PROVED: the mutated statement is true (no half-edge of the component is on the mirror line, by [S20])',
         MUT['K15'], ['fun q hq hl => stage13_candidate_not_meetsLine ⟨q, hq, hl⟩']),
        ('K16', 'refuted at the candidate\'s own half-edge: its cell is odd ([S22])', R('K16'),
         ['fun h => absurd ((h (0, 2) Side.south (.refl _)).symm.trans (stage13_candidate_odd (0, 2) Side.south (.refl _)))',
          '  (by decide)']),
        ('K17', 'refuted at the candidate\'s own half-edge: its cell is not a corner ([S23])', R('K17'),
         ['fun h => stage13_candidate_no_corner (0, 2) Side.south (.refl _) (h (0, 2) Side.south (.refl _))']),
        ('K18', 'refuted at stage13Candidate: the target holds there ([S40]), not on the mirror-image loop', R('K18'),
         ['fun h => absurd (h stage13Candidate stage13_candidate_residual) (by decide)']),
        ('K19', 'refuted at the half-edge <(0, -3), north> of the mirror-image loop: in blankOne12, not on the witness loop, '
         'and none of its four nearby half-edges lies at an even cell, a cell of Gamma_13 or a corner', R('K19'),
         ['by',
          '  intro h',
          '  rcases h (0, -3) Side.north (by decide) with hl | ⟨q, hq, hc⟩',
          '  · exact absurd hl (by decide)',
          '  · have key : ∀ r : LatticeHalfEdge, r ∈ stage13Nearby ⟨(0, -3), Side.north⟩ →',
          '        parity (blankStage13 r.cell) ≠ 0 ∧ r.cell ∉ blankCore ∧ r.cell ∉ stage13Corners := by decide',
          '    obtain ⟨h0, h1, h2⟩ := key q hq',
          '    rcases hc with c0 | c1 | c2',
          '    · rw [lapIter_thirteen_blank] at c0',
          '      exact h0 c0',
          '    · exact h1 ((gammaCell_stage13_iff q.cell).mp c1)',
          '    · exact h2 ((isCornerCell_stage13_iff q.cell).mp c2)']),
        ('K20', 'refuted at (1, 0): count 1 at stage 14, not in the core', R('K20'),
         ['fun h => absurd ((visitCount_blankStage14 (1, 0)).symm.trans (h (1, 0))) (by decide)']),
        ('K21', 'refuted by decide (closed)', R('K21'), ['by decide']),
        ('K22', 'refuted by [S35] at (0, 0)', R('K22'),
         ['fun h => stage14_no_attachment (0, 0) Side.north (h (0, 0) Side.north)']),
        ('K23', 'refuted by [S36] at (0, 0)', R('K23'), ['fun h => stage14_no_companionCell (0, 0) (h (0, 0))']),
        ('K24', 'refuted at the candidate\'s own half-edge ([S37])', R('K24'),
         ['fun h => stage13_candidate_off_next_gamma (0, 2) Side.south (.refl _) (h (0, 2) Side.south (.refl _))']),
        ('K25', 'refuted by the occurrence at 13 ([S41]): 15 ≤ 13 is false', R('K25'),
         ['fun h => absurd (h.2 13 stage13Candidate blankResidualOccurrence_thirteen) (by decide)']),
        ('K27', 'refuted by decide (closed)', R('K27'), ['by decide']),
        ('K28', 'refuted at (1, 0): count 0 in lap 12, in blankEast', R('K28'),
         ['fun h => absurd ((visitCount_blankStage12 (1, 0)).symm.trans (h (1, 0))) (by decide)']),
        ('K29', 'refuted at the cell (0, 0)', R('K29'),
         ['fun h => absurd (congrFun (lapSymbols_blankStage12.symm.trans h) (0, 0)) (by decide)']),
        ('K30', 'refuted at the cell (0, 0)', R('K30'),
         ['fun h => absurd (congrFun (lapSymbols_blankStage13.symm.trans h) (0, 0)) (by decide)']),
        ('K31', 'refuted at the cell (0, 0)', R('K31'),
         ['fun h => absurd (congrFun (lapSymbols_blankStage11.symm.trans h) (0, 0)) (by decide)']),
        ('K32', 'refuted by the field minimal of the lap at 4 (the frozen stage-13 itinerary returns at 4)', R('K32'),
         ['fun h => h.elim (fun lap hlen => lap.minimal 4 (by rw [hlen]; decide) ⟨by decide, by decide⟩)']),
    ]
    assert [k for k, *_ in C] == [k for k, *_ in CONTROLS if k != 'K26']
    lines = ['import TurmiteLean.Parity.All', '',
             '-- Companions of the Lean-level controls (kind (ii)); K26 has no companion: whether its mutated statement holds',
             '-- (an occurrence at a return later than 13) is not known and is not investigated in this milestone.', '']
    for k, what, statement, proof in C:
        want = R(k) if k != 'K15' else MUT[k]
        assert statement == want, k
        assert numerals(statement) == numerals(stmt(FROM[k])), (k, 'a stage index was mutated')
        lines += [f'-- [{k}] from [{FROM[k]}]: {what}', OPEN, f'example : {statement} :=' + (' by' if proof[0] == 'by' else '')]
        lines += ['  ' + x for x in (proof[1:] if proof[0] == 'by' else proof)]
        lines += ['']
    open(compf, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print('wrote the companion file', compf, 'with', len(C), 'examples')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
