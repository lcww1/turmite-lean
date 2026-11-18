"""Conformance file generator of the m6-stage3-residual-components milestone. Adapted from the previous milestone's
make_conformance.py (docs/m6_stage3_oc_witness_evidence/). Extracts, BY SCRIPT, the statement texts [S1]-[S38] and the
definition texts [D1]-[D13] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of the fixed statements file statements_s9.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each
statement (label order), `#check <block>` and `example : <statement> := <theorem name>` (the bare name), each preceded
by `open TurmiteLean TurmiteLean.Parity Classical in`; then, for each definition, an rfl-level example built from its
block: for a constant `example : <name> = (<body> : <type>) := rfl`, for a definition with binders (the sealed note's
form) `example : ∀ <binders>, <name> <arguments> = (<body> : <type>) := fun <arguments> => rfl`; then, for each
definition, `#check (<declared type of the block> : Type)` where the declared type is `<type>` for a constant and
`∀ <binders>, <type>` otherwise (read by the scope scan, check (d)).
With --negative it writes instead the fourteen Lean-level negative controls N1-N14 of the sealed note (each must FAIL
to elaborate; all inside the evaluation boundary; nothing is evaluated).
Usage: python3 -I make_conformance.py <statements_s9.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
STATEMENTS_SHA = '77c8664d008ee5dfc712638870c0a4f0ace26201da55ab1558bf0b054f9d8508'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == (['D1', 'S1'] + ['D%d' % k for k in range(2, 12)] + ['S%d' % k for k in range(2, 30)]
                  + ['D12', 'D13'] + ['S%d' % k for k in range(30, 39)]), labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 51, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from the fixed statements file statements_s9.md\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % STATEMENTS_SHA)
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
    """Returns name, binders (list of '(x : T)' groups), argument names, type, body (joined to one line)."""
    name, blk = blocks[lab]
    head, body = blk.split(' :=', 1)
    rest = head[len('def ' + name):]
    binders = []
    k = 0
    while True:
        while k < len(rest) and rest[k] == ' ':
            k += 1
        if k < len(rest) and rest[k] == '(':
            depth, j = 0, k
            while True:
                if rest[j] == '(':
                    depth += 1
                elif rest[j] == ')':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            binders.append(rest[k:j + 1])
            k = j + 1
        else:
            break
    assert rest[k:].startswith(': '), (lab, rest[k:])
    typ = rest[k + 2:].strip()
    args = []
    for b in binders:
        m = re.fullmatch(r'\((\S+) : (.+)\)', b)
        assert m, (lab, b)
        args.append(m.group(1))
    return name, binders, args, typ, ' '.join(l.strip() for l in body.strip().split('\n'))
SLABS = ['S%d' % k for k in range(1, 39)]
DLABS = ['D%d' % k for k in range(1, 14)]
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of the fixed statements file, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    for lab in DLABS:
        name, binders, args, typ, body = parse_def(lab)
        if binders:
            lines += [f'-- [{lab}] {name}: the constant equals the body of its block at every argument (definitional)', OPEN,
                      f'example : ∀ {" ".join(binders)}, {name} {" ".join(args)} = ({body} : {typ}) := '
                      f'fun {" ".join("_" for _ in args)} => rfl', '']
        else:
            lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN,
                      f'example : {name} = ({body} : {typ}) := rfl', '']
    for lab in DLABS:
        name, binders, args, typ, body = parse_def(lab)
        if binders:
            # the declared type of the block, written as the non-dependent arrow type (no binder variable occurs in a
            # later binder type or in the result type: asserted), so that no unused binder name is printed
            btypes = []
            for b, x in zip(binders, args):
                bt = re.fullmatch(r'\((\S+) : (.+)\)', b).group(2)
                btypes.append('(' + bt + ')' if '→' in bt else bt)
            for k, x in enumerate(args):
                later = ' '.join(btypes[k + 1:]) + ' ' + typ
                assert not re.search(r'(?<![\w.])' + re.escape(x) + r'(?![\w])', later), (lab, x)
            decl = ' → '.join(btypes + [typ])
        else:
            decl = typ
        lines += [f'-- [{lab}] {name}: the declared type of its block', OPEN, f'#check ({decl} : Type)', '']
else:
    controls = [
        ('N1 [S35] with the `¬ ` deleted', sub('S35', '¬ ', ''), 'stage3_no_allOddCornerFreeResidual'),
        ('N2 [S37] with `3` replaced by `1` (an index shift)',
         sub('S37', 'BlankResidualOccurrence 3 p', 'BlankResidualOccurrence 1 p'), 'no_blankResidualOccurrence_three'),
        ('N3 [S2] with `lapIter 3 blank` replaced by `lapIter 2 blank`',
         sub('S2', 'lapIter 3 blank', 'lapIter 2 blank'), 'tiling_stage3_eq_allLeft'),
        ('N4 [S4] with ` ∨ x ∈ blankRing` deleted (the visited set of stage 2)',
         sub('S4', ' ∨ x ∈ blankRing', ''), 'visitedIter_three_blank'),
        ('N5 [S5] with `blankRing` replaced by `blankCore`', sub('S5', 'blankRing', 'blankCore'), 'stage3_odd_iff'),
        ('N6 [S6] with `stage3Corners` replaced by `blankRing`', sub('S6', 'stage3Corners', 'blankRing'), 'stage3_corner_iff'),
        ('N7 [S14] with `12` replaced by `8`', sub('S14', '= 12', '= 8'), 'stage3Anchors_length'),
        ('N8 [S21] with `= 0` replaced by `= 1`', sub('S21', '= 0', '= 1'), 'stage3_component_even_cell'),
        ('N9 [S18] with `c.2 = 0` replaced by `c.1 = 0`', sub('S18', 'c.2 = 0', 'c.1 = 0'), 'stage3_meetsLine_iff'),
        ('N10 [S19] with `1 ≤ c.2` replaced by `0 ≤ c.2`', sub('S19', '1 ≤ c.2', '0 ≤ c.2'), 'stage3_aboveLine_iff'),
        ('N11 [S25] with `stage3OuterAnchors` replaced by `stage3InnerAnchors`',
         sub('S25', 'stage3OuterAnchors', 'stage3InnerAnchors'), 'stage3_outer_off_gamma'),
        ('N12 [S32] with `= 0` replaced by `= 1`', sub('S32', '= 0', '= 1'), 'stage3_every_component_has_even_cell'),
        ('N13 [S10] with `blankRing` replaced by `blankCore`', sub('S10', 'blankRing', 'blankCore'), 'stage3_ring_sides_covered'),
        ('N14 [S16] with `⟨mirrorAnchor c, Side.south⟩` replaced by `⟨c, Side.south⟩`',
         sub('S16', '⟨mirrorAnchor c, Side.south⟩', '⟨c, Side.south⟩'), 'stage3_mirror_component'),
    ]
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
