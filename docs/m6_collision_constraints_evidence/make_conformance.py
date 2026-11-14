"""Conformance file generator of the m6-collision-constraints milestone. Adapted from the previous milestone's
make_conformance.py (docs/m6_finite_flux_evidence/). Extracts, BY SCRIPT, the statement texts [S1]-[S48] and the
definition texts [D1]-[D10] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of section 9 of the milestone's brief (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each
statement, `#check (<block>)` and `example : <statement> := <theorem name>` (the bare name), each preceded by
`open TurmiteLean TurmiteLean.Parity Classical in` (Classical open, so that each `if` elaborates with the instance
the module used); then, for each definition, an rfl-level example built from its block (the constant applied to
its binders equals the block's body: `fun ... => rfl`, `Iff.rfl` for the proposition [D4]); then, for each
definition, `#check (<arrow type of the block's binders and result> : Type)` (read by the scope scan, check (d)).
With --negative it writes instead the twelve Lean-level negative controls N1-N12 of the brief (each must FAIL to
elaborate; none evaluates anything): N1 [S4] with the two sides of the subtraction exchanged; N2 [S1] with 1 and -1
exchanged; N3 [S22] without the both-arcs term; N4 [S26] without the both-arcs count; N5 [S14] without the upper
zero-boundary hypothesis; N6 [S16] without the lower unvisited-cell hypothesis; N7 [S12] without the upper boundary
term; N8 [S47] and N9 [S45] without the same-visited-set conjunct; N10 [S41] with the desired collision conclusion
inserted as a premise; N11 [S41] with a derived fact (AdmissibleChange) inserted as a premise; N12 [S29] modulo 2.
Usage: python3 -I make_conformance.py <brief.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
BRIEF_SHA = '576865f434765ddc1c282a8fe53e23e7e595d3a7464e069ebe360d592f48cb9c'
assert hashlib.sha256(data).hexdigest() == BRIEF_SHA, 'not the milestone brief'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == (['D1', 'D2'] + ['S%d' % k for k in range(1, 9)] + ['D3'] + ['S%d' % k for k in range(9, 20)]
                  + ['D%d' % k for k in range(4, 10)] + ['S%d' % k for k in range(20, 37)] + ['D10']
                  + ['S%d' % k for k in range(37, 49)]), labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 58, 'duplicate block'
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
def parse_def(lab):
    name, blk = blocks[lab]
    head, body = blk.split(' :=\n', 1)
    head = re.sub(r'^(noncomputable )?def ' + re.escape(name) + ' ', '', head)
    binders = re.findall(r'\(([^():]+) : ([^()]+)\)', head)
    result = head[head.rindex(') : ') + len(') : '):]
    assert head == ' '.join('(%s : %s)' % b for b in binders) + ' : ' + result, (lab, head)
    names = [n for ns, _ in binders for n in ns.split()]
    types = [t for ns, t in binders for _ in ns.split()]
    return name, binders, names, types, result, ' '.join(l.strip() for l in body.split('\n'))
SLABS = ['S%d' % k for k in range(1, 49)]
DLABS = ['D%d' % k for k in range(1, 11)]
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of section 9 of the brief, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    for lab in DLABS:
        name, binders, names, types, result, body = parse_def(lab)
        quant = '∀ ' + ' '.join('(%s : %s)' % b for b in binders) + ', '
        app = name + ' ' + ' '.join(names)
        if result == 'Prop':
            ex = f'example : {quant}{app} ↔ ({body}) := fun {" ".join("_" for _ in names)} => Iff.rfl'
        else:
            ex = f'example : {quant}{app} = ({body}) := fun {" ".join("_" for _ in names)} => rfl'
        lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN, ex, '']
    for lab in DLABS:
        name, binders, names, types, result, body = parse_def(lab)
        arrow = ' → '.join(('(%s)' % t if '→' in t else t) for t in types + [result])
        lines += [f'-- [{lab}] {name}: the arrow type of the binders and result of its block', OPEN,
                  f'#check ({arrow} : Type)', '']
else:
    upper12 = ' - (-1 : Int) ^ L * ((δ ⟨(j, y₀ + (L : Int)), Side.south⟩).val : Int)'
    visconj = ' ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited'
    concl41 = ('(∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → alternatingSum L '
               '(fun a => changeContribution (lapIter r blank) (blankReturnChange r s) (j, y₀ + (a : Int))) % 4 = 0) → ')
    adm41 = 'AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited) (blankReturnChange r s) → '
    controls = [
        ('N1 [S4] with the two sides of the subtraction exchanged (an incorrect sign in the symbol difference)',
         sub('S4', '((changedField σ δ x).val : Int) - ((σ x).val : Int)', '((σ x).val : Int) - ((changedField σ δ x).val : Int)'),
         'changedField_val_sub'),
        ('N2 [S1] with `1` and `-1` exchanged (an incorrect sign in the flip0 table)',
         sub('S1', '(if parity a = 0 then 1 else -1)', '(if parity a = 0 then -1 else 1)'), 'flip0_val_sub'),
        ('N3 [S22] with ` + 2 * (if bothArcs δ x then 1 else 0)` deleted (omission of the both-arcs term)',
         sub('S22', ' + 2 * (if bothArcs δ x then 1 else 0)', ''), 'entryLabelSum_eq_mask_add_two_both'),
        ('N4 [S26] with ` + positionCount L (fun a => bothArcs δ (H a))` deleted (the both-arcs count omitted)',
         sub('S26', ' + positionCount L (fun a => bothArcs δ (H a))', ''), 'change_sum_emod_four_of_label_balance'),
        ('N5 [S14] with the hypothesis `δ ⟨(j, y₀ + (L : Int)), Side.south⟩ = 0 →` deleted (a boundary condition dropped)',
         sub('S14', 'δ ⟨(j, y₀ + (L : Int)), Side.south⟩ = 0 → ', ''), 'column_label_balance_of_zero_boundary'),
        ('N6 [S16] with `V (j, y₀ - 1) = false →` deleted (a boundary condition dropped)',
         sub('S16', 'V (j, y₀ - 1) = false → ', ''), 'column_label_balance'),
        ('N7 [S12] with the upper boundary term ` - (-1 : Int) ^ L * ((δ ⟨(j, y₀ + (L : Int)), Side.south⟩).val : Int)` deleted',
         sub('S12', upper12, ''), 'column_label_flux'),
        ('N8 [S47] with ` ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited` deleted (the same-visited-set restriction omitted)',
         sub('S47', visconj, ''), 'column_run_excludes_changed_return'),
        ('N9 [S45] with the same conjunct deleted (the same-visited-set restriction omitted)',
         sub('S45', visconj, ''), 'column_run_excludes_changed_return_of_sum'),
        ('N10 [S41] with the desired collision conclusion inserted as a premise after `BlankReturnDataEq r s →`',
         sub('S41', 'BlankReturnDataEq r s → ', 'BlankReturnDataEq r s → ' + concl41), 'collision_column_run_constraint'),
        ('N11 [S41] with a derived fact `AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited) (blankReturnChange r s) →` inserted after `BlankReturnDataEq r s →`',
         sub('S41', 'BlankReturnDataEq r s → ', 'BlankReturnDataEq r s → ' + adm41), 'collision_column_run_constraint'),
        ('N12 [S29] with its `% 4` replaced by `% 2` (modulo 2 in place of modulo 4)',
         sub('S29', '% 4', '% 2'), 'column_run_change_sum_emod_four'),
    ]
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
