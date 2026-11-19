"""Mechanical reconciliation (Phase A, step 3b of the brief) of the agent's Phase-0 derivation (own_classification.md,
own_eval.lean/.out, own_eval14.lean/.out, gate_proof.lean; hashed or read-only in Phase 0) with the fixed statements
(statements_s13.md) and the orchestrating session's sealed note (sealed_note.md), milestone
m6-stage13-residual-components. Reads files only (every file it opens is printed); writes nothing; prints one line per
item -- AGREE (same content), FORM (same content, different form; the difference is named) or DIFFER -- and a summary;
exit 0 iff no item DIFFERs.
The only cell computations are Python transliterations, on the explicit box [-30, 30]^2, of the if-chain field
definitions (the fixed [D3], [D4], [D8] and the agent's own12, own13, own14, gateStage12, gateStage13) and of the reviewed
list template `loopHalfEdges` (Stage3Components.lean:45) at the anchor (0, 2); everything else compares list contents and
the recorded outputs of the Phase-0 scratch evaluations. No lap is applied by this script and nothing about any stage is
computed beyond reading those definitions and outputs.
Usage: python3 -I reconcile.py <A dir> <SEALED dir> <REPO dir>"""
import os, re, sys

A, SEALED, REPO = sys.argv[1], sys.argv[2], sys.argv[3]
opened = []
def read(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()

own_cls = read(os.path.join(A, 'own_classification.md'))
ev = read(os.path.join(A, 'own_eval.lean'))
evo = read(os.path.join(A, 'own_eval.out'))
ev14 = read(os.path.join(A, 'own_eval14.lean'))
ev14o = read(os.path.join(A, 'own_eval14.out'))
gate = read(os.path.join(A, 'gate_proof.lean'))
stm = read(os.path.join(SEALED, 'statements_s13.md'))
note = read(os.path.join(SEALED, 'sealed_note.md'))
early = read(os.path.join(REPO, 'TurmiteLean/Parity/BlankEarlyStages.lean'))
s89 = read(os.path.join(REPO, 'TurmiteLean/Parity/BlankStage89.lean'))
s1011 = read(os.path.join(REPO, 'TurmiteLean/Parity/BlankStage1011.lean'))
s3c = read(os.path.join(REPO, 'TurmiteLean/Parity/Stage3Components.lean'))

CELL = re.compile(r'\((-?\d+),\s*(-?\d+)\)')
HE = re.compile(r'⟨\((-?\d+),\s*(-?\d+)\),\s*Side\.(\w+)⟩')
HE_OUT = re.compile(r'\{ cell := \((-?\d+), (-?\d+)\), side := TurmiteLean\.Side\.(\w+) \}')

def def_body(text, name):
    m = re.search(r'^def ' + re.escape(name) + r'\b[^\n]*?:=(.*?)(?=^\S|\Z)', text, flags=re.M | re.S)
    assert m, name
    return m.group(1)

def cells(text, name):
    return [(int(a), int(b)) for a, b in CELL.findall(def_body(text, name))]

def halfedges(text, name):
    return [((int(a), int(b)), s) for a, b, s in HE.findall(def_body(text, name))]

lists = {}
for n in ['blankCore', 'blankRing']:
    lists[n] = cells(early, n)
lists['blankEast'] = cells(s89, 'blankEast')
for n in ['blankThree11', 'blankTwo11', 'blankOne11']:
    lists[n] = cells(s1011, n)
for n in ['blankTwo12', 'blankOne12', 'stage13Corners']:
    lists[n] = cells(stm, n)
for n in ['ownTwo12', 'ownNew12', 'ownKept12', 'ownCandidates13']:
    lists[n] = cells(ev, n)
lists['ownOne12'] = lists['ownNew12'] + lists['ownKept12']
assert def_body(ev, 'ownOne12').strip() == 'ownNew12 ++ ownKept12'
lists['ownTwo12@14'] = cells(ev14, 'ownTwo12')
lists['ownOne12@14'] = cells(ev14, 'ownOne12')
lists['gateTwo12'] = cells(gate, 'gateTwo12')
lists['gateOne12'] = cells(gate, 'gateOne12')
traces = {'blankCoreTrace': halfedges(early, 'blankCoreTrace'), 'blankEastTrace': halfedges(s89, 'blankEastTrace'),
          'ownTrace12': halfedges(ev, 'ownTrace12'), 'ownTrace13': halfedges(ev, 'ownTrace13'),
          'ownTrace14': halfedges(ev14, 'ownTrace14'), 'gateComponent': halfedges(gate, 'gateComponent')}

def chain(text, name, rename=None):
    body = def_body(text, name)
    steps = [(l, int(v)) for l, v in re.findall(r'if x ∈ (\w+) then (\d+)', body)]
    assert len(steps) == body.count('if x ∈'), (name, body)
    tail = re.findall(r'else (\d+)\s*$', body.strip())
    assert tail and tail[0] == '0', (name, body)
    if rename:
        steps = [(rename.get(l, l), v) for l, v in steps]
    return steps

fields = {
    '[D3] blankStage12': chain(stm, 'blankStage12'),
    '[D4] blankStage13': chain(stm, 'blankStage13'),
    '[D8] blankStage14': chain(stm, 'blankStage14'),
    'own12': chain(ev, 'own12'),
    'own13': chain(ev, 'own13'),
    'own14': chain(ev14, 'own14', {'ownTwo12': 'ownTwo12@14', 'ownOne12': 'ownOne12@14'}),
    'gateStage12': chain(gate, 'gateStage12'),
    'gateStage13': chain(gate, 'gateStage13'),
}
def value(steps, x):
    for l, v in steps:
        if x in lists[l]:
            return v
    return 0
box = [(x, y) for x in range(-30, 31) for y in range(-30, 31)]
inbox = all(c in box for l in lists.values() for c in l)

results = []
def item(label, ok, detail, form=None):
    status = 'AGREE' if ok and not form else ('FORM' if ok else 'DIFFER')
    results.append(status)
    print('%-6s %s: %s%s' % (status, label, detail, ('' if not form else ' [form: ' + form + ']')))

def same_set(a, b):
    return sorted(set(a)) == sorted(set(b)) and len(a) == len(set(a)) and len(b) == len(set(b))

# 1. lists
item('D1 blankTwo12 vs my ownTwo12 / gateTwo12', same_set(lists['blankTwo12'], lists['ownTwo12']) and
     same_set(lists['blankTwo12'], lists['gateTwo12']) and same_set(lists['blankTwo12'], lists['ownTwo12@14']),
     '%d cells each' % len(lists['blankTwo12']), 'other order' if lists['blankTwo12'] != lists['ownTwo12'] else None)
item('D2 blankOne12 vs my ownOne12 / gateOne12', same_set(lists['blankOne12'], lists['ownOne12']) and
     same_set(lists['blankOne12'], lists['gateOne12']) and same_set(lists['blankOne12'], lists['ownOne12@14']),
     '%d cells each' % len(lists['blankOne12']), 'other order' if lists['blankOne12'] != lists['ownOne12'] else None)
# 2. fields on the box and outside it
for fixed, mine in [('[D3] blankStage12', 'own12'), ('[D3] blankStage12', 'gateStage12'), ('[D4] blankStage13', 'own13'),
                    ('[D4] blankStage13', 'gateStage13'), ('[D8] blankStage14', 'own14')]:
    diffs = [x for x in box if value(fields[fixed], x) != value(fields[mine], x)]
    nz = sum(1 for x in box if value(fields[fixed], x) != 0)
    item('%s vs my %s on [-30, 30]^2' % (fixed, mine), not diffs and inbox,
         'differing cells: %s; nonzero cells: %d; all lists inside the box: %s; both chains end in else 0, so both are 0 '
         'outside the box' % (diffs[:5], nz, inbox), 'if-chain in another order' if fields[fixed] != fields[mine] else None)
# 3. periods
def block(out, i):
    blocks, cur = [], []
    for line in out.split('\n'):
        if line and not line[0].isspace() and cur:
            blocks.append('\n'.join(cur)); cur = []
        if line:
            cur.append(line)
    if cur:
        blocks.append('\n'.join(cur))
    return blocks[i], len(blocks)
_, n_ev = block(evo, 0)
_, n_ev14 = block(ev14o, 0)
item('own_eval.out / own_eval14.out output counts', n_ev == 23 and n_ev14 == 8, '%d and %d #eval outputs' % (n_ev, n_ev14))
e6, _ = block(evo, 5); e12, _ = block(evo, 11); f4, _ = block(ev14o, 3)
item('[S3]/[S4] stage-12 period vs my E6 and ownTrace12', traces['ownTrace12'] == traces['blankCoreTrace'] and
     e6.replace(' ', '') == '((true,true,true),true,true,4)', 'ownTrace12 = blankCoreTrace; E6 = %s' % e6.strip())
item('[S8]/[S9] stage-13 period vs my E12 and ownTrace13', traces['ownTrace13'] == traces['blankCoreTrace'] and
     e12.replace(' ', '') == '((true,true,true),true,4)', 'ownTrace13 = blankCoreTrace; E12 = %s' % e12.strip())
item('[S31]/[S32] stage-14 period vs my F4 and ownTrace14', traces['ownTrace14'] == traces['blankEastTrace'] and
     f4.replace(' ', '') == '((true,true,true),true,true)', 'ownTrace14 = blankEastTrace; F4 = %s' % f4.strip())
# 4. visit counts
def counts(b):
    return {(int(a), int(c)): int(n) for a, c, n in re.findall(r'\(\((-?\d+), (-?\d+)\), (\d+)\)', b)}
e7, _ = block(evo, 6); e13, _ = block(evo, 12); f5, _ = block(ev14o, 4)
for lab, b, lst in [('[S5] lap-12 counts vs my E7', e7, 'blankCore'), ('[S10] frozen stage-13 counts vs my E13', e13, 'blankCore'),
                    ('[S33] frozen stage-14 counts vs my F5', f5, 'blankEast')]:
    c = counts(b)
    item(lab, c == {x: 1 for x in lists[lst]} and 'true' in b, 'positive counts %s (all period cells in the box: %s)' %
         (sorted(c.items()), 'true' in b), 'statement as "if x ∈ %s then 1 else 0", mine as a count in the cell list' % lst)
# 5. visited sets: same right-hand sides
def rhs(text, name):
    m = re.search(name + r'[^\n]*?↔\s*(.*?)\s*:= by', text, flags=re.S)
    return ' '.join(m.group(1).split()) if m else None
r11 = re.search(r'\*\*\[S11\] visitedIter_twelve_blank\*\*.*?↔ (.*?) : Prop\)', stm, flags=re.S).group(1)
r12 = re.search(r'\*\*\[S12\] visitedIter_thirteen_blank\*\*.*?↔ (.*?) : Prop\)', stm, flags=re.S).group(1)
item('[S11] V12 vs my gate_visitedIter_twelve', rhs(gate, 'theorem gate_visitedIter_twelve') == ' '.join(r11.split()), r11)
item('[S12] V13 vs my gate_visitedIter_thirteen', rhs(gate, 'theorem gate_visitedIter_thirteen') == ' '.join(r12.split()), r12)
e9, _ = block(evo, 8)
item('V12 = V13 = V11 (34 cells) in my E9', e9.replace(' ', '').startswith('(34,34,34,true,true,true,34,true,true)'), e9.strip())
# 6. odd cells, Gamma13 cells, odd off Gamma13, corners
e14, _ = block(evo, 13); e15, _ = block(evo, 14); e16, _ = block(evo, 15)
odd = [(int(a), int(b)) for a, b in re.findall(r'\(\((-?\d+), (-?\d+)\), \d+, \d+\)', e14)]
item('[S13] odd cells vs my E14', same_set(odd, lists['blankCore'] + lists['blankOne12']), '%d cells' % len(odd))
item('[S14] cells of Gamma13 vs my E13', sorted(counts(e13)) == sorted(lists['blankCore']), 'blankCore')
off = [(int(a), int(b)) for a, b in CELL.findall(e15.split(']')[0])]
item('[S15] odd cells off Gamma13 vs my E15 / ownCandidates13', same_set(off, lists['blankOne12']) and
     same_set(lists['ownCandidates13'], lists['blankOne12']), '%d cells' % len(off))
cor = [(int(a), int(b)) for a, b in CELL.findall(e16.split(']')[0])]
item('[D5]/[S16] corners of V13 vs my E16', same_set(cor, lists['stage13Corners']), '%s' % cor,
     None if cor == lists['stage13Corners'] else 'other order')
# 7. the candidate component and the survivors
tmpl = def_body(s3c, 'loopHalfEdges')
c0 = (0, 2)
loop = []
for mm in re.finditer(r'⟨(c|\(c\.1( - 1)?, c\.2( - 1)?\)), Side\.(\w+)⟩', tmpl):
    if mm.group(1) == 'c':
        cell = c0
    else:
        cell = (c0[0] - (1 if mm.group(2) else 0), c0[1] - (1 if mm.group(3) else 0))
    loop.append((cell, mm.group(4)))
item('[S17] loopHalfEdges (0, 2) (8 half-edges, from Stage3Components.lean:45) vs my gateComponent',
     len(loop) == 8 and same_set(loop, traces['gateComponent']), '%s' % loop, 'other order' if loop != traces['gateComponent'] else None)
e18, _ = block(evo, 17)
surv = [((int(a), int(b)), s) for a, b, s in HE_OUT.findall(e18)]
item('[S43] the eight half-edges with an occurrence vs my E18 survivors', same_set(surv, loop), '%d survivors' % len(surv))
cand_fixed = ((0, 2), 'south'); cand_mine = ((-1, 1), 'north')
item('[D6] stage13Candidate vs my gateCand', cand_fixed in loop and cand_mine in loop,
     'fixed <(0, 2), S>, mine <(-1, 1), N>, both on the loop', 'another representative of the same component')
# 8. (g): the exclusion of the other 88 within the four entries of stage13Nearby ([D7]: p, cross p, cross (I p),
#    cross (I (cross p))) = my alternating distances k = 0, 1, 2, 3
e20, _ = block(evo, 19)
rows = re.findall(r'\(\((-?\d+), (-?\d+)\),\s*TurmiteLean\.Side\.(\w+),\s*some \((\d+), \{[^}]*\}, \[([^\]]*)\]\)\)', e20)
ks = [int(k) for *_, k, _ in rows]
below = sum(1 for a, b, s, k, cl in rows if k == '0' and 'c below' in cl)
own_corner = sum(1 for a, b, s, k, cl in rows if k == '0' and 'c below' not in cl and 'e corner' in cl)
other = sum(1 for a, b, s, k, cl in rows if k != '0')
covered = all((k == '0' and 'c below' in cl) or any(t in cl for t in ['d even', 'a2 cell', 'e corner']) for a, b, s, k, cl in rows)
item('[S27]/[S28] exclusion of the other candidates (note: 8 / 48 / 12 / 28) vs my E20',
     len(rows) == 88 and max(ks) <= 3 and covered and (below, own_corner, other) == (48, 12, 28),
     '88 excluded, max k = %d, every failing entry is w.2 < 0 or an even / Gamma13 / corner cell: %s; split 8 / %d / %d / %d'
     % (max(ks), covered, below, own_corner, other), 'my 28 = 10 + 9 + 5 + 4 by first clause')
# 9. stage 14
f6, _ = block(ev14o, 5); f7, _ = block(ev14o, 6)
item('[S34] cells of Gamma14 vs my F5', sorted(counts(f5)) == sorted(lists['blankEast']), 'blankEast')
item('[S35]/[S36] no attachment site, no companion cell vs my F6', f6.strip().endswith('[])') and
     all(v == 'false' for v in re.findall(r'\(\(-?\d+, -?\d+\), (true|false)\)', f6)), 'F6: exchange criterion false at the 4 count-1 cells; sites []')
f7c = re.findall(r'\(\((-?\d+), (-?\d+)\), (\d+), (true|false)\)', f7)
item('[S37]/[S38] lookahead on the cells of the loop vs my F7', len(f7c) == 4 and all(n == '0' and b == 'false' for *_, n, b in f7c) and
     same_set([(int(a), int(b)) for a, b, *_ in f7c], sorted(set(c for c, _ in loop))),
     'stage-14 counts 0 at the 4 cells of the loop; none passed once')
# 10. gates and verdict
item('gate decision', '## (h) The gate\n\nOPENED' in own_cls and '**MY GATE.**' in note, 'both opened (mine 20:17:04, the note: 19:14:01)')
item('expected verdict', 'A (occurrence at stage 13)' in own_cls and 'Expected verdict: **A, an occurrence at stage 13.**' in note, 'A and A')
print('files opened:')
for p in opened:
    print('  ' + p)
print('summary: %d AGREE, %d FORM, %d DIFFER' % (results.count('AGREE'), results.count('FORM'), results.count('DIFFER')))
sys.exit(1 if 'DIFFER' in results else 0)
