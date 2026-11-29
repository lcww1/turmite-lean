#!/usr/bin/env python3
"""iif_first_lines.py -- for every driver run of record under A/w2/runs (the files *driver*.out and *driver*.err that
the record invocations of iif_audit.py wrote), write the run's name, the size of its standard error, the size of its
standard output and the FULL first line of its standard output into A/driver_first_lines_v1.txt (a new file: the
script refuses to overwrite it). Displays counts, and the full first line of every run that is not one of the 42
evidence copies (those are counted, not displayed). Reads only under A; writes only that one file. Run with
python3 -I, after the compaction C-1, for the hand-back (no Lean, no verifier, no git)."""
import os
import sys

A = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
     'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/iif')
RUNS = os.path.join(A, 'w2', 'runs')
OUT = os.path.join(A, 'driver_first_lines_v1.txt')

if os.path.exists(OUT):
    sys.exit('refusing to overwrite ' + OUT)

names = sorted(n[:-len('.out')] for n in os.listdir(RUNS) if 'driver' in n and n.endswith('.out'))
rows = []
for n in names:
    with open(os.path.join(RUNS, n + '.out'), 'rb') as f:
        out = f.read()
    errp = os.path.join(RUNS, n + '.err')
    errsize = os.path.getsize(errp) if os.path.exists(errp) else -1
    first = out.split(b'\n')[0].decode('utf-8', 'backslashreplace')
    rows.append((n, errsize, out.count(b'\n'), len(out), first))

with open(OUT, 'x', encoding='utf-8') as f:
    for r in rows:
        f.write('%s\tstderr %d B\tstdout %d lines, %d B\t%s\n' % r)

print('driver runs:', len(rows), '; evidence copies among them:', sum('_evidence_driver' in r[0] for r in rows))
print('standard error sizes seen (B):', sorted(set(r[1] for r in rows)), '(-1 = no .err file)')
print('wrote', OUT)
PREFIX = 'scripts/plateau_terminal_sliding/KernelReference.lean:307:0: error: V7: '
ev = [r for r in rows if '_evidence_driver' in r[0]]
print('evidence copies whose first line begins with the V7 error prefix:', sum(r[4].startswith(PREFIX) for r in ev),
      'of', len(ev), '(their lines are in the file, not displayed)')
for r in rows:
    if '_evidence_driver' not in r[0]:
        print('%s | stderr %d B | stdout %d lines | %s' % (r[0], r[1], r[2], r[4]))
