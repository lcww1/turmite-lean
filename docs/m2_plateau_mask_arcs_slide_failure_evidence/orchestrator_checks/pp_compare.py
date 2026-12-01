#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): compare, as printed by Lean, each fixed target proposition with
the type of the subagent's theorem of the agreed name. Input: the output of `lake env lean` on the conformance file
made by make_conform_orch.py (for each theorem: `<PROP> : Prop`, then `@<name> : <TYPE>`, then the axioms line).
The comparison is of the two printed texts after (a) joining lines and collapsing white space and (b) turning the
brackets of the LEADING binder group of the theorem's type into round ones (implicit `{u v : Nat}` against the
target's explicit `(u v : Nat)`); the binder brackets found are reported. Nothing else is normalised: a statement
that Lean accepts as definitionally equal but prints differently is reported as DIFFERENT.
usage: python3 -I pp_compare.py <conformance output>"""
import re
import sys

text = open(sys.argv[1], encoding='utf-8').read()
NAMES = ['returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt']
NS = 'TurmiteLean.Highways.PlateauSlideFailure.'
AX = "depends on axioms: "
lines = text.split('\n')
# split into top-level messages: a message starts at a line that does not begin with a space
msgs = []
for l in lines:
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
props = [m for m in msgs if m.endswith(': Prop')]
ok_all = True
for name in NAMES:
    th = [m for m in msgs if any(m.startswith(pre + name + ' : ') for pre in ('@' + NS, '@', NS, ''))]   # Lean prints no @ when every binder is explicit
    ax = [m for m in msgs if re.match(r"^'(%s)?%s' (depends on axioms: |does not depend on any axioms)" % (re.escape(NS), re.escape(name)), m)]
    assert len(th) == 1, (name, len(th))
    assert len(ax) == 1, (name, len(ax))
    i = msgs.index(th[0])
    target = msgs[i - 1]
    assert target.endswith(' : Prop'), target[-40:]
    target = target[:-len(' : Prop')]
    ty = th[0].split(' : ', 1)[1]
    m = re.match(r'^∀ ((?:[{(⦃\[][^{}()⦃⦄\[\]]*[})⦄\]] ?)+), ', ty)
    lead = m.group(1) if m else ''
    brackets = re.findall(r'[{(⦃\[]', lead)
    norm = ty
    if m:
        norm = '∀ ' + lead.replace('{', '(').replace('}', ')').replace('⦃', '(').replace('⦄', ')') + ', ' + ty[m.end():]
    same = norm == target
    ok_all &= same
    print('%s' % name)
    print('   leading binder groups of the theorem as printed: %s | opening brackets: %s' % (lead, ''.join(brackets)))
    print('   printed type equals the printed target (after the bracket normalisation only): %s' % same)
    if not same:
        print('   target : %s' % target)
        print('   theorem: %s' % norm)
    print('   %s' % ax[0])
    deps = sorted(x.strip() for x in ax[0].split(AX, 1)[1].strip('[]').split(',')) if AX in ax[0] else []
    print('   axioms within the foundation allowlist: %s' % (set(deps) <= {'propext', 'Classical.choice', 'Quot.sound'}))
print('ALL THREE PRINTED TYPES EQUAL THE PRINTED TARGETS: %s' % ok_all)
