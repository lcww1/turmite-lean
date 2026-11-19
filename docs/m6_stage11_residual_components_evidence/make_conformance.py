"""Conformance and control-file generator of the m6-stage11-residual-components milestone. Adapted by this milestone's
agent from docs/m6_stage9_residual_components_evidence/make_conformance.py. Extracts, BY SCRIPT, the statement texts
[S1]-[S21] and the definition texts [D1]-[D9] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>**
/ **[D<n>] <name>** of the fixed statements file statements_s11.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)` and each [D] block is `def <name> : <type> := <body>`, and writes the extracted texts to
brief_statements.txt. Modes:
  default            the conformance file: for each statement (label order) `#check <block>` and
                     `example : <statement> := <theorem name>` (the bare name), each preceded by
                     `open TurmiteLean TurmiteLean.Parity Classical in`; then, for each definition (all nine are constants),
                     the sealed note's form `example : <name> = (<body> : <type>) := rfl`; then `#check (<type> : Type)` for
                     each definition (read by the scope scan, check (d));
  --negative <dir>   the twenty Lean-level rejected-proof controls K1-K20 of the sealed note (N3), each ALONE in a file
                     <dir>/K<n>.lean with the two diagnostics options before it; each must FAIL to elaborate; each mutated
                     statement is derived from its fixed block by one asserted replacement that touches no stage index;
  --companions <f>   the companion file (kind (ii)): C0 and the refutations of K1-K8, K10-K15, K17-K20 and the proof of
                     K16 (the mutated statement of K16 is true); K9 has no companion. Each mutated statement is the same
                     text as in its control, derived by the same replacement.
Every control and companion is preceded by a marker line `-- [<label>] from [S<n>]` (read by the scope scan, rule (f4)).
The TEXT of every control file is scanned by scope_scan.py (item (f)) BEFORE it is compiled.
Usage: python3 -I make_conformance.py <statements_s11.md> <out .lean> <brief_statements.txt> [--negative <dir>]
       [--companions <file>]"""
import sys, re, hashlib, os
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
rest = sys.argv[4:]
negdir = rest[rest.index('--negative') + 1] if '--negative' in rest else None
compf = rest[rest.index('--companions') + 1] if '--companions' in rest else None
data = open(src, 'rb').read()
STATEMENTS_SHA = '732a62437b4c025ca82662da337568db522c9eb5062ff7ddafae5a8990fad3d1'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == (['D%d' % k for k in range(1, 8)] + ['S%d' % k for k in range(1, 13)] + ['D8', 'D9'] +
                  ['S%d' % k for k in range(13, 22)]), labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 30, 'duplicate block'
DEFPARTS = {}
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        m = re.fullmatch(r'def ' + re.escape(name) + r' : (.+?) := (.+)', blk)
        assert m and '\n' not in blk, lab
        DEFPARTS[lab] = (m.group(1), m.group(2))
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from the fixed statements file statements_s11.md\n')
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
SLABS = ['S%d' % k for k in range(1, 22)]
DLABS = ['D%d' % k for k in range(1, 10)]
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
CONTROLS = [
    ('K1', 'S19', 'the `¬ ` before AllOddCornerFreeResidual deleted', sub('S19', '¬ AllOddCornerFreeResidual', 'AllOddCornerFreeResidual')),
    ('K2', 'S2', '`= blankStage10` replaced by `= blankStage9`', sub('S2', '= blankStage10', '= blankStage9')),
    ('K3', 'S7', '`= blankStage11` replaced by `= blankStage10`', sub('S7', '= blankStage11', '= blankStage10')),
    ('K4', 'S12', '` ∨ x ∈ blankLap10Trace.map HalfEdge.cell` deleted', sub('S12', ' ∨ x ∈ blankLap10Trace.map HalfEdge.cell', '')),
    ('K5', 'S13', '` ∨ x ∈ blankOne11` deleted', sub('S13', ' ∨ x ∈ blankOne11', '')),
    ('K6', 'S14', '`blankStage11Trace` replaced by `blankLap10Trace`', sub('S14', 'blankStage11Trace', 'blankLap10Trace')),
    ('K7', 'S10', '`blankStage11Trace` replaced by `blankLap10Trace`', sub('S10', 'blankStage11Trace', 'blankLap10Trace')),
    ('K8', 'S9', '`= 20` replaced by `= 44`', sub('S9', '= 20', '= 44')),
    ('K9', 'S21', '`13 ≤ r` replaced by `r ≤ 13`', sub('S21', '13 ≤ r', 'r ≤ 13')),
    ('K10', 'S1', '`= blankStage10` replaced by `= blankStage11`', sub('S1', '= blankStage10', '= blankStage11')),
    ('K11', 'S8', '`blankStage11Trace` replaced by `blankLap10Trace`', sub('S8', 'blankStage11Trace', 'blankLap10Trace')),
    ('K12', 'S6', '`= blankStage11` replaced by `= blankStage10`', sub('S6', '= blankStage11', '= blankStage10')),
    ('K13', 'S15', '`blankOff11` replaced by `blankOne11`', sub('S15', 'blankOff11', 'blankOne11')),
    ('K14', 'S3', '`blankLap10Trace` replaced by `blankStage11Trace`', sub('S3', 'blankLap10Trace', 'blankStage11Trace')),
    ('K15', 'S5', '`blankLap10Trace` replaced by `blankStage11Trace`', sub('S5', 'blankLap10Trace', 'blankStage11Trace')),
    ('K16', 'S18', '`= 0` replaced by `= 1`', sub('S18', '= 0', '= 1')),
    ('K17', 'S17', 'the hypothesis `w ∈ blankOff11 → ` deleted', sub('S17', 'w ∈ blankOff11 → ', '')),
    ('K18', 'S11', '` ∨ x ∈ blankRing` deleted', sub('S11', ' ∨ x ∈ blankRing', '')),
    ('K19', 'S20', 'the `¬ ` before BlankResidualOccurrence deleted', sub('S20', '¬ BlankResidualOccurrence', 'BlankResidualOccurrence')),
    ('K20', 'S4', '`= 44` replaced by `= 20`', sub('S4', '= 44', '= 20')),
]
assert len(CONTROLS) == 20
for k, lab, what, s in CONTROLS:
    assert numerals(s) == numerals(stmt(lab)), (k, 'a stage index was mutated')
    assert not re.search(r'(?<![\w\'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d\d+)', s) or \
        all(int(x) <= 11 for x in numerals(s)), (k, s)
    assert not re.search(r'lapSymbols\s+(blankStage11|\(lapIter 11)', s), (k, s)
    assert not re.search(r'lapVisited\s+(blankStage11|\(lapIter 11)', s), (k, s)
MUT = {k: s for k, _, _, s in CONTROLS}
FROM = {k: lab for k, lab, _, _ in CONTROLS}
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
    print('wrote the 20 rejected-proof controls into', negdir)
if compf is not None:
    C = [
        ('C0', 'S20', 'the commission\'s occurrence statement, refuted by the fixed statement',
         '¬ ∃ p : LatticeHalfEdge, BlankResidualOccurrence 11 p',
         ['fun h => h.elim (fun p hp => no_blankResidualOccurrence_eleven p hp)']),
        ('K1', 'S19', 'refuted at axisEdge', '¬ (' + MUT['K1'] + ')',
         ['fun h => stage11_no_allOddCornerFreeResidual axisEdge (h axisEdge)']),
        ('K2', 'S2', 'refuted at the cell (0, 0)', '¬ (' + MUT['K2'] + ')',
         ['fun h => absurd (congrFun (lapIter_ten_blank.symm.trans h) (0, 0)) (by decide)']),
        ('K3', 'S7', 'refuted at the cell (0, 0)', '¬ (' + MUT['K3'] + ')',
         ['fun h => absurd (congrFun (lapIter_eleven_blank.symm.trans h) (0, 0)) (by decide)']),
        ('K4', 'S12', 'refuted at (2, 2): in the lap-10 cell list, not in the block', '¬ (' + MUT['K4'] + ')',
         ['fun h => absurd ((h (2, 2)).mp ((visitedIter_eleven_blank (2, 2)).mpr (Or.inr (Or.inr (by decide)))))',
          '  (by decide)']),
        ('K5', 'S13', 'refuted at (1, 0): odd, in blankOne11, not in blankThree11', '¬ (' + MUT['K5'] + ')',
         ['fun h => absurd ((h (1, 0)).mp ((stage11_odd_iff (1, 0)).mpr (Or.inr (by decide)))) (by decide)']),
        ('K6', 'S14', 'refuted at (2, 2): in the lap-10 cell list, not in the stage-11 one', '¬ (' + MUT['K6'] + ')',
         ['fun h => absurd ((gammaCell_stage11_iff (2, 2)).mp ((h (2, 2)).mpr (by decide))) (by decide)']),
        ('K7', 'S10', 'refuted at (2, 2): the two counts differ', '¬ (' + MUT['K7'] + ')',
         ['fun h => absurd ((visitCount_blankStage11 (2, 2)).symm.trans (h (2, 2))) (by decide)']),
        ('K8', 'S9', 'refuted by the field minimal of the lap at 20', '¬ (' + MUT['K8'] + ')',
         ['fun h => h.elim (fun lap hlen => lap.minimal 20 (by rw [hlen]; decide) ⟨by decide, by decide⟩)']),
        ('K10', 'S1', 'refuted at the cell (0, 0)', '¬ (' + MUT['K10'] + ')',
         ['fun h => absurd (congrFun (lapSymbols_blankStage9.symm.trans h) (0, 0)) (by decide)']),
        ('K11', 'S8', 'refuted by decide (closed)', '¬ (' + MUT['K11'] + ')', ['by decide']),
        ('K12', 'S6', 'refuted at the cell (0, 0)', '¬ (' + MUT['K12'] + ')',
         ['fun h => absurd (congrFun (lapSymbols_blankStage10.symm.trans h) (0, 0)) (by decide)']),
        ('K13', 'S15', 'refuted at (1, 0): in blankOne11, a cell of Gamma_11', '¬ (' + MUT['K13'] + ')',
         ['fun h => ((h (1, 0)).mpr (by decide)).2 ((gammaCell_stage11_iff (1, 0)).mpr (by decide))']),
        ('K14', 'S3', 'refuted by decide (closed)', '¬ (' + MUT['K14'] + ')', ['by decide']),
        ('K15', 'S5', 'refuted at (2, 2): the two counts differ', '¬ (' + MUT['K15'] + ')',
         ['fun h => absurd ((visitCount_blankStage10 (2, 2)).symm.trans (h (2, 2))) (by decide)']),
        ('K16', 'S18', 'PROVED: the mutated statement is true (p\'s own half-edge, odd by hypothesis)', MUT['K16'],
         ['fun p hodd _ => ⟨p.cell, p.side, .refl _, hodd⟩']),
        ('K17', 'S17', 'refuted at the half-edge <(-2, -1), north>: no nearby entry has an even cell',
         '¬ (' + MUT['K17'] + ')',
         ['fun h => absurd (h (-2, -1) Side.north) (by rw [lapIter_eleven_blank]; decide)']),
        ('K18', 'S11', 'refuted at (1, 0), a ring cell', '¬ (' + MUT['K18'] + ')',
         ['fun h => absurd ((h (1, 0)).mp ((visitedIter_ten_blank (1, 0)).mpr (Or.inr (by decide)))) (by decide)']),
        ('K19', 'S20', 'refuted at axisEdge', '¬ (' + MUT['K19'] + ')',
         ['fun h => no_blankResidualOccurrence_eleven axisEdge (h axisEdge)']),
        ('K20', 'S4', 'refuted by the field period of the lap: the stage-10 itinerary is not at the axis edge at 20',
         '¬ (' + MUT['K20'] + ')',
         ['fun h => h.elim (fun lap hlen => absurd (show itinerary blankStage10 20 = axisEdge from hlen ▸ lap.period)',
          '  (by decide))']),
    ]
    lines = ['import TurmiteLean.Parity.All', '',
             '-- Companions of the Lean-level controls (kind (ii)); K9 has no companion: whether its mutated statement holds',
             '-- is not known (it holds vacuously if no occurrence exists at all).', '']
    for k, lab, what, statement, proof in C:
        if k != 'C0':
            want = ('¬ (' + MUT[k] + ')') if k != 'K16' else MUT[k]
            assert statement == want, k
        assert numerals(statement) == numerals(stmt(lab)), (k, 'a stage index was mutated')
        # K8 and K20: their closure decides need the recursion depth (the failed round D4 without it, F2)
        opt = ['set_option maxRecDepth 4096 in'] if k in ('K8', 'K20') else []
        lines += [f'-- [{k}] from [{lab}]: {what}', OPEN] + opt + [f'example : {statement} :=']
        lines += ['  ' + x for x in proof]
        lines += ['']
    open(compf, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print('wrote the companion file', compf, 'with', len(C), 'examples')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
