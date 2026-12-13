#!/usr/bin/env python3
"""Orchestrator (lvs): the lines in which the captured output of the run of record of the accepted verifier differs
from the previous run's verify_parity_output.txt (a blob of the parent commit), by kind. Text only: reads the captured
output, starts `git show` once, writes nothing.
usage: python3 -I verifier_output_diff_kinds_lvs.py <captured verifier output>"""
import collections, difflib, re, subprocess, sys, time
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
OLD = 'docs/m2_north_edge_history_shortest_gap_evidence/verify_parity_output.txt'
assert len(sys.argv) == 2, __doc__
new = open(sys.argv[1], encoding='utf-8').read().split('\n')
r = subprocess.run(['git', '-C', REPO, 'show', BASE + ':' + OLD], capture_output=True); assert r.returncode == 0
old = r.stdout.decode('utf-8').split('\n')
print('written %s GMT' % time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()))
print('lines: this run %d, previous run %d (each text ends with a line feed: %s, %s)' % (len(new) - 1, len(old) - 1, new[-1] == '', old[-1] == ''))
PROG = re.compile(r'^\S \[\d+/\d+\] (Built|Replayed|Building|Ran) (\S+)')
def kind(l):
    m = PROG.match(l)
    return m.group(1) if m else None
for name, T in (('this run', new), ('previous run', old)):
    c = collections.Counter(kind(l) or 'not a progress line' for l in T[:-1])
    print('%s, lines by kind: %s' % (name, dict(sorted(c.items()))))
plus, minus = [], []
for l in difflib.unified_diff(old, new, lineterm='', n=0):
    if l.startswith(('+++', '---', '@@')): continue
    (plus if l[0] == '+' else minus).append(l[1:])
print('differing lines (unified diff without context): only in this run %d, only in the previous run %d' % (len(plus), len(minus)))
for name, S in (('only in this run', plus), ('only in the previous run', minus)):
    c = collections.Counter(kind(l) or 'not a progress line' for l in S)
    print('   %s, by kind: %s' % (name, dict(sorted(c.items()))))
np_, nm = [l for l in plus if not kind(l)], [l for l in minus if not kind(l)]
print('differing lines that are not progress lines: %d and %d | the two lists equal as multisets: %s' % (len(np_), len(nm), collections.Counter(np_) == collections.Counter(nm)))
strip = lambda T: [l for l in T if not kind(l)]
print('all lines that are not progress lines: %d and %d | equal as multisets: %s | equal in order: %s' % (
    len(strip(new)), len(strip(old)), collections.Counter(strip(new)) == collections.Counter(strip(old)), strip(new) == strip(old)))
mod = lambda T, v: sorted(kind(l) and PROG.match(l).group(2) for l in T if kind(l) == v)
bn, bo, rn, ro = mod(new, 'Built'), mod(old, 'Built'), mod(new, 'Replayed'), mod(old, 'Replayed')
print('modules with a Built line: this run %d (distinct %d), previous run %d' % (len(bn), len(set(bn)), len(bo)))
print('modules with a Replayed line: this run %d (distinct %d), previous run %d (distinct %d)' % (len(rn), len(set(rn)), len(ro), len(set(ro))))
print('Built modules of this run under TurmiteLean.Parity.: %d | others: %s' % (sum(1 for m in bn if m.startswith('TurmiteLean.Parity.')), [m for m in bn if not m.startswith('TurmiteLean.Parity.')]))
print('modules Replayed in the previous run and neither Replayed nor Built in this run: %s' % sorted(set(ro) - set(rn) - set(bn)))
print('modules Replayed in this run and not in the previous run: %s' % sorted(set(rn) - set(ro)))
tail = lambda T: [l for l in T if 'warning' in l.lower() or 'error' in l.lower()]
print('lines containing warning or error (any case): this run %d, previous run %d' % (len(tail(new)), len(tail(old))))
