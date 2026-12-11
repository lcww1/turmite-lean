#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): compare, as printed by Lean, each of the TWO fixed target
propositions with the type of the subagent's theorem of the agreed name. Input: the output of `lake env lean` on the
conformance file made by make_conform_orch_neh.py. Expected top-level messages, per theorem and in this order (ten in all, five per theorem):
  `<PROP> : Prop`, `<name> : <TYPE>` (both with proof terms printed), `<PROP> : Prop`, `<name> : <TYPE>` (plain),
  then the dependencies line of `#print axioms`.
The comparison is of the two printed texts after (a) joining lines and collapsing white space and (b) turning the
brackets of the LEADING binder group of the theorem's type into round ones. Nothing else is normalised: a statement
that Lean accepts as definitionally equal but prints differently is reported as DIFFERENT.
usage: python3 -I pp_compare_neh.py <conformance output>"""
import re
import sys

text = open(sys.argv[1], encoding='utf-8').read()
NAMES = ('topRight_cell_even_and_south_history_eq_north_history', 'topRight_cell_visit_iff_north_history_odd_of_gap_three')
NS = 'TurmiteLean.Highways.PlateauNorthEdgeHistory.'
AX = 'depends on axioms: '
msgs = []
for l in text.split('\n'):
    if l[:1] not in ('', ' '):
        msgs.append([l])
    elif msgs and l.strip():
        msgs[-1].append(l)
msgs = [re.sub(r'\s+', ' ', ' '.join(m)).strip() for m in msgs]
print('top-level messages in the output: %d' % len(msgs))
bad = [m for m in msgs if re.search(r'\berror\b|\bwarning\b|sorry', m)]
print('messages with error, warning or sorry: %d' % len(bad))
for m in bad:
    print('   ', m[:300])
assert len(msgs) == 5 * len(NAMES), (len(msgs), [m[:60] for m in msgs])
ok_all = True
for NAME, label, i in [(nm, lb, 5 * k + off) for k, nm in enumerate(NAMES) for lb, off in (('proof terms printed', 0), ('plain', 2))]:
    target, th = msgs[i], msgs[i + 1]
    assert target.endswith(' : Prop'), target[-40:]
    target = target[:-len(' : Prop')]
    pre = [p for p in ('@' + NS, '@', NS, '') if th.startswith(p + NAME + ' : ')]
    assert pre, th[:120]
    ty = th.split(' : ', 1)[1]
    m = re.match(r'^∀ ((?:[{(⦃\[][^{}()⦃⦄\[\]]*[})⦄\]] ?)+), ', ty)
    lead = m.group(1) if m else ''
    norm = ty
    if m:
        norm = '∀ ' + lead.replace('{', '(').replace('}', ')').replace('⦃', '(').replace('⦄', ')') + ', ' + ty[m.end():]
    same = norm == target
    ok_all &= same
    print('%s (%s)' % (NAME, label))
    print('   the theorem is printed with the prefix %r; leading binder groups as printed: %s' % (pre[0], lead))
    print('   elided proof terms (the mark ⋯) in the printed type: %d' % ty.count('⋯'))
    print('   printed type equals the printed target (after the bracket normalisation only): %s' % same)
    if not same:
        print('   target : %s' % target)
        print('   theorem: %s' % norm)
for k, NAME in enumerate(NAMES):
  ax = msgs[5 * k + 4]
  assert re.match(r"^'(%s)?%s' (depends on axioms: |does not depend on any axioms)" % (re.escape(NS), re.escape(NAME)), ax), ax[:120]
  print('   %s' % ax)
  deps = sorted(x.strip() for x in ax.split(AX, 1)[1].strip('[]').split(',')) if AX in ax else []
  print('   axioms within the foundation allowlist: %s' % (set(deps) <= {'propext', 'Classical.choice', 'Quot.sound'}))
print('ALL %d PRINTED TYPES (two per theorem, %d theorems) EQUAL THE PRINTED TARGETS: %s' % (2 * len(NAMES), len(NAMES), ok_all))
