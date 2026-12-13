#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compare each of the FOUR signatures that the focused driver
captured (Lean prints it with fully qualified names, outside every namespace, proof terms printed) with my fixed
target propositions as Lean printed them from review_lvs/targets_printed.lean (inside the namespace, with the three
namespaces open, so with short names; of the eight printed targets of that output the first of each pair, the one
with proof terms printed).
Normalisation, stated in full: (1) in the captured text the namespace prefixes listed below are removed wherever they
precede a name (longest first); (2) in the target text `Parity.blank` is written `blank` (the same constant,
TurmiteLean.Parity.blank: in the conformance environment Lean prints one qualifier); (3) both texts: lines joined,
white space collapsed, and the space that a line break leaves after an opening parenthesis or before a closing one
removed. Nothing else. Also lists every fully qualified constant of the captured text and counts elision marks.
Reads two files; writes nothing.
usage: python3 -I signatures_vs_targets_lvs.py <captured signatures file> <output of targets_printed.lean>"""
import hashlib, re, sys
cap = open(sys.argv[1], encoding='utf-8').read()
conf = open(sys.argv[2], encoding='utf-8').read()
NAMES = ('topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
         'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three')
NS = 'TurmiteLean.Highways.PlateauLastVisitSupportArcs.'
PREFIXES = ['TurmiteLean.Highways.PlateauFirstContact.', 'TurmiteLean.Highways.PlateauSeparation.', 'TurmiteLean.Parity.', 'TurmiteLean.']


def blocks(text):
    out = []
    for l in text.split('\n'):
        if l[:1] not in ('', ' '):
            out.append([l])
        elif l.strip() and out:
            out[-1].append(l)
    return [' '.join(b) for b in out]


def norm(s):
    s = re.sub(r'\s+', ' ', s).strip()
    return s.replace('( ', '(').replace(' )', ')')


print('captured file: %d bytes, %d lines, sha256 %s' % (len(cap.encode('utf-8')), cap.count('\n'), hashlib.sha256(cap.encode('utf-8')).hexdigest()))
cb = blocks(cap)
tb = [b for b in blocks(conf) if b.rstrip().endswith(': Prop')]
print('captured signature blocks: %d | printed targets in the output of targets_printed.lean: %d (the first of each pair, proof terms printed, is used)' % (len(cb), len(tb)))
assert len(cb) == len(NAMES) and len(tb) == 2 * len(NAMES), (len(cb), len(tb))
print('elision marks in the captured text: %d | in the targets used: %s | in the other printed targets: %s' % (cap.count('⋯'), [tb[2 * k].count('⋯') for k in range(len(NAMES))], [tb[2 * k + 1].count('⋯') for k in range(len(NAMES))]))
consts = sorted(set(re.findall(r"TurmiteLean(?:\.[A-Za-z_][A-Za-z0-9_']*)+", cap)))
print('fully qualified constants in the captured text (%d):' % len(consts))
for c in consts:
    print('   %s  (%d)' % (c, len(re.findall(re.escape(c) + r"(?![A-Za-z0-9_'.])", cap))))
for k, NAME in enumerate(NAMES):
    c, t = cb[k], tb[2 * k]
    assert c.startswith(NS + NAME + ' : '), c[:90]
    ty = c[len(NS + NAME + ' : '):]
    for p in PREFIXES:
        ty = ty.replace(p, '')
    tgt = norm(t)[:-len(' : Prop')].replace('Parity.blank', 'blank')
    same = norm(ty) == tgt
    print('%s: captured signature equals my printed target after the stated normalisation: %s' % (NAME, same))
    if not same:
        print('   captured: ' + norm(ty)); print('   target  : ' + tgt)
