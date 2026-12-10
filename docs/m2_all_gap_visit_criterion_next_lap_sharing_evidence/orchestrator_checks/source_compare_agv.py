#!/usr/bin/env python3
"""Orchestrator (agv): three read-only source comparisons between the two new modules and the accepted module
TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean (named files only; no process started).
(1) The prescribed-cell conjunction: lines 224-232 of ShortestGap.lean (the hypothesis hc of the private
    shares_of_onGamma_succ, the commission's reference) against every occurrence of a hypothesis `(hc : ...)` in the
    two new modules, as bytes; where hc is a statement's last binder, the two characters " :" that end the binder
    list are removed first, and the output says so.
(2) The statement of the new public topRight_cell_shares_of_onGamma_succ against the statement of the private
    shares_of_onGamma_succ (ShortestGap.lean from line 222 to the `:= by` that ends the statement), after replacing
    the head `private theorem shares_of_onGamma_succ` by `theorem topRight_cell_shares_of_onGamma_succ`.
(3) Each private theorem of NextLapSharing.lean and of VisitCriterion.lean whose name also names a private theorem
    of ShortestGap.lean: statement and proof as bytes (from the line of its head to the line before the next
    blank line that is followed by a line beginning at column 0).
usage: python3 -I source_compare_agv.py"""
import hashlib, re
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SG = REPO + 'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean'
VC = REPO + 'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean'
NL = REPO + 'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean'
src = {p: open(p, encoding='utf-8').read() for p in (SG, VC, NL)}
short = {SG: 'ShortestGap.lean', VC: 'VisitCriterion.lean', NL: 'NextLapSharing.lean'}
for p in (SG, VC, NL):
    print('%s: %d lines, sha256 %s' % (short[p], src[p].count('\n'), hashlib.sha256(src[p].encode('utf-8')).hexdigest()))

# (1)
ref = '\n'.join(src[SG].split('\n')[223:232])
assert ref.lstrip().startswith('(hc : c ∈ walkFootprint') and ref.rstrip().endswith('d.1 ≤ c.1))'), ref[:80]
print('\n(1) reference: ShortestGap.lean lines 224-232, %d bytes, sha256 %s' % (len(ref.encode('utf-8')), hashlib.sha256(ref.encode('utf-8')).hexdigest()[:16]))
for p in (VC, NL):
    lines = src[p].split('\n')
    starts = [i for i, l in enumerate(lines) if l.lstrip().startswith('(hc : ')]
    for i in starts:
        got = '\n'.join(lines[i:i + 9])
        tail = ''
        if got.endswith(' :'):          # the hypothesis is the statement's last binder: the colon that ends the binders follows it
            got, tail = got[:-2], ' (after removing the two characters " :" that end the binder list on line %d)' % (i + 9)
        print('    %s lines %d-%d: byte-identical to the reference%s: %s' % (short[p], i + 1, i + 9, tail, got == ref))
    print('    %s: lines with `(hc : `: %d | lines with `hc :` in any other form: %d' % (
        short[p], len(starts), sum(1 for l in lines if re.search(r'\bhc\s*:', l) and not l.lstrip().startswith('(hc : '))))

# (2)
def statement(text, head):
    i = text.index('\n' + head) + 1
    j = text.index(':= by', i)
    return text[i:j + len(':= by')], text[:i].count('\n') + 1, text[:j].count('\n') + 1
a, a1, a2 = statement(src[SG], 'private theorem shares_of_onGamma_succ ')
b, b1, b2 = statement(src[NL], 'theorem topRight_cell_shares_of_onGamma_succ ')
a_renamed = a.replace('private theorem shares_of_onGamma_succ ', 'theorem topRight_cell_shares_of_onGamma_succ ', 1)
print('\n(2) private statement: ShortestGap.lean lines %d-%d (%d bytes) | public statement: NextLapSharing.lean lines %d-%d (%d bytes)' % (a1, a2, len(a.encode()), b1, b2, len(b.encode())))
print('    identical after the change of the head only: %s' % (a_renamed == b))

# (3)
def private_blocks(text):
    lines = text.split('\n')
    out = {}
    i = 0
    while i < len(lines):
        m = re.match(r"private theorem ([A-Za-z_][A-Za-z0-9_']*)", lines[i])
        if m:
            j = i + 1
            while j < len(lines) and not (lines[j] == '' and (j + 1 >= len(lines) or not lines[j + 1].startswith(' '))):
                j += 1
            out[m.group(1)] = (i + 1, j, '\n'.join(lines[i:j]))
            i = j
        else:
            i += 1
    return out
blocks = {p: private_blocks(src[p]) for p in (SG, VC, NL)}
for p in (SG, VC, NL):
    print('\n(3) private theorems of %s (%d): %s' % (short[p], len(blocks[p]), ', '.join('%s %d-%d' % (n, v[0], v[1]) for n, v in blocks[p].items())))
for p in (NL, VC):
    for n, (s, e, body) in blocks[p].items():
        if n in blocks[SG]:
            s0, e0, body0 = blocks[SG][n]
            print('    %s %s (lines %d-%d) vs ShortestGap.lean (lines %d-%d): byte-identical statement and proof: %s' % (short[p], n, s, e, s0, e0, body == body0))
        else:
            print('    %s %s (lines %d-%d): no private theorem of that name in ShortestGap.lean' % (short[p], n, s, e))
for n in ('arcEntry_label_eq', 'changeMask_of_sides_ne'):
    print('    %s: VisitCriterion.lean copy equals NextLapSharing.lean copy: %s' % (n, blocks[VC][n][2] == blocks[NL][n][2]))
for p in (VC, NL):
    code = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src[p], flags=re.S).split('\n')
    for k, l in enumerate(code):
        if not l.lstrip().startswith('--') and ('< v' in l or '≤ ρ' in l or '≤ v' in l or 'v ≤' in l or 'ρ ≤' in l or '< ρ' in l):
            print('    %s line %d: %s' % (short[p], k + 1, l.strip()[:150]))
for kw in ('u + ρ + 2', 'u + ρ + 3', 'u + ρ + 4', 'v = ', '< v', '≤ ρ', 'sorry'):
    print('    occurrences of %r outside comments — VisitCriterion.lean code lines: %d | NextLapSharing.lean code lines: %d' % (
        kw, *[sum(l.count(kw) for l in re.sub(r'/-.*?-/', '', src[p], flags=re.S).split('\n') if not l.lstrip().startswith('--')) for p in (VC, NL)]))
