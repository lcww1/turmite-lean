#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts): compare each of the EIGHT signatures that the focused driver
captured (Lean prints it with fully qualified names, outside every namespace, proof terms printed) with my fixed
target propositions as Lean printed them in my conformance run with proof terms printed (inside the namespace, with
the three namespaces open, so with short names; of the sixteen printed targets of that output the first of each pair).
Normalisation, stated in full: (1) in the captured text the namespace prefixes listed below are removed wherever they
precede a name (longest first); (2) in the target text `Parity.blank` is written `blank` (the same constant,
TurmiteLean.Parity.blank: in the conformance environment Lean prints one qualifier); (3) both texts: lines joined,
white space collapsed, and the space that a line break leaves after an opening parenthesis or before a closing one
removed. Nothing else. Also lists every fully qualified constant of the captured text and counts elision marks.
Reads two files; writes nothing.
usage: python3 -I signatures_vs_targets_fcv.py <captured signatures file> <my conformance output>"""
import hashlib, re, sys
cap = open(sys.argv[1], encoding='utf-8').read()
conf = open(sys.argv[2], encoding='utf-8').read()
NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four', 'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three', 'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ', 'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')
NS = 'TurmiteLean.Highways.PlateauFirstContactVisitCount.'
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
print('captured signature blocks: %d | printed targets in my conformance output: %d (the first of each pair, proof terms printed, is used)' % (len(cb), len(tb)))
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
