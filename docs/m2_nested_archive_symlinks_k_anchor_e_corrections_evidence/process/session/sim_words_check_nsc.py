#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): read-only word search over every
script and Lean file (.py, .sh, .zsh, .sh.txt, .lean) of both parties' scratch folders of this milestone, for words
that a stage evaluator, a trajectory enumerator, a simulator of the turmite or a solver search would contain.
Replica trees and mounted images of the controls are skipped (they hold copies of repository scripts). Prints, per
word, the number of files that contain it (case ignored) and the file names with their counts. A count is a count of
a WORD: what the files with "simulat" simulate is said by the control harness itself (labelled faults around the
guard). usage: python3 -I sim_words_check_nsc.py <scratchpad>"""
import collections, os, sys
SP = sys.argv[1]
ROOTS = ['nsc', 'review_nsc', 'nsc_run', 'nsc_final', 'nsc_inputs_open', 'nsc_inputs_phase2', 'nsc_inputs_paper', 'nsc_inputs_p2',
         'nsc_inputs_p3', 'nsc_inputs_p4', 'nsc_inputs_commit']
WORDS = ['lapIter', 'golly', 'pysat', 'minisat', 'cadical', 'solver', 'trajector', 'simulat', 'visitcount', '#eval', '#reduce', 'langton']
files = []
for r in ROOTS:
    for dp, dn, fn in os.walk(os.path.join(SP, r)):
        if '/mnt' in dp or '/vol/' in dp or dp.endswith('/vol') or '/replica' in dp: continue
        for f in sorted(fn):
            if f.endswith(('.py', '.sh', '.zsh', '.lean', '.sh.txt')): files.append(os.path.join(dp, f))
print('scripts and Lean files examined (replica trees and mounted images skipped): %d' % len(files))
hits = collections.defaultdict(list)
for p in files:
    low = open(p, encoding='utf-8', errors='replace').read().lower()
    for w in WORDS:
        n = low.count(w.lower())
        if n: hits[w].append((os.path.basename(p), n))
for w in WORDS:
    v = hits.get(w, [])
    names = collections.Counter()
    for name, n in v: names[name] = max(names[name], n)
    print('%-11s files %3d | distinct names %2d | %s' % (w, len(v), len(names), '; '.join('%s x%d' % kv for kv in sorted(names.items()))))
