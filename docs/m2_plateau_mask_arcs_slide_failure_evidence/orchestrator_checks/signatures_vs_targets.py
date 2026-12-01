#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): compare the signatures that the focused driver captured (Lean
prints them with fully qualified names, outside every namespace) with my fixed target propositions as Lean printed
them in my conformance run (inside the namespace, with the three namespaces open, so with short names).
Normalisation, stated in full: (1) in the captured text the namespace prefixes listed below are removed wherever they
precede a name (longest first); (2) in the target text `Parity.blank` is written `blank` (the same constant,
TurmiteLean.Parity.blank: in the conformance environment the short form is ambiguous, so Lean prints one qualifier);
(3) both texts: lines joined, white space collapsed, and the space that a line break leaves after an opening
parenthesis or before a closing one removed. Nothing else. Also lists every fully qualified constant of the captured
text. Reads two files; writes nothing.
usage: python3 -I signatures_vs_targets.py <captured signatures file> <my conformance output>"""
import re, sys
cap = open(sys.argv[1], encoding='utf-8').read()
conf = open(sys.argv[2], encoding='utf-8').read()
NAMES = ['returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt']
NS = 'TurmiteLean.Highways.PlateauSlideFailure.'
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


cb = blocks(cap)
tb = [b for b in blocks(conf) if b.rstrip().endswith(': Prop')]
print('captured signature blocks: %d | printed targets in my conformance output: %d' % (len(cb), len(tb)))
assert len(cb) == 3 and len(tb) == 3
consts = sorted(set(re.findall(r'TurmiteLean(?:\.[A-Za-z_][A-Za-z0-9_\']*)+', cap)))
print('fully qualified constants in the captured text (%d):' % len(consts))
for c in consts:
    print('   ' + c)
ok = True
for name, c, t in zip(NAMES, cb, tb):
    assert c.startswith(NS + name + ' : '), c[:90]
    ty = c[len(NS + name + ' : '):]
    for p in PREFIXES:
        ty = ty.replace(p, '')
    tgt = norm(t)[:-len(' : Prop')].replace('Parity.blank', 'blank')
    same = norm(ty) == tgt
    ok &= same
    print('%s: captured signature equals my printed target after the stated normalisation: %s' % (name, same))
    if not same:
        print('   captured: ' + norm(ty)); print('   target  : ' + tgt)
print('ALL THREE: %s' % ok)
