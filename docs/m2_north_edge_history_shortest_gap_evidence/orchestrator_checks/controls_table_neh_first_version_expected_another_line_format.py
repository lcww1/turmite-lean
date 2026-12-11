#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): read the subagent's table of control results (one line per control, fields separated by
' | ': name | what was changed | command: ... | exit N | first diagnostic line: ...) and count the rows by the
program the command runs (the checker's `check`, the checker's `scan`, the shell driver), by exit status and by the
rule that begins the diagnostic line. Text only; reads one file, writes nothing.
usage: python3 -I controls_table_neh.py <results.txt>"""
import collections, hashlib, re, sys
b = open(sys.argv[1], 'rb').read()
print('results file: %d bytes, sha256 %s' % (len(b), hashlib.sha256(b).hexdigest()))
rows = [l for l in b.decode('utf-8').split('\n') if l.strip()]
out = []
for l in rows:
    m = re.match(r'^(\S+) \| (.*?) \| command: (.*?) \| exit (\d+) \| first diagnostic line: (.*)$', l)
    assert m, l[:100]
    name, what, cmd, ex, diag = m.groups()
    if 'check_outputs.py check' in cmd: kind = 'check'
    elif 'check_outputs.py scan' in cmd: kind = 'scan'
    elif re.search(r'verify_plateau_north_edge_history\.sh', cmd): kind = 'shell'
    else: kind = 'other'
    rule = (re.match(r'^(W\d+|scan|verify_plateau_north_edge_history: refused \((\w+)\)|check_outputs\.py)', diag) or [None])[0] or ('pass line' if 'passed' in diag else 'other')
    out.append((name, kind, int(ex), rule, what, diag))
print('rows: %d | distinct names: %d' % (len(out), len(set(o[0] for o in out))))
print('by program:', dict(collections.Counter(o[1] for o in out)))
for k in ('check', 'scan', 'shell', 'other'):
    sel = [o for o in out if o[1] == k]
    if sel:
        print('  %s rows %d: by exit status %s' % (k, len(sel), dict(sorted(collections.Counter(o[2] for o in sel).items()))))
        print('     first word of the diagnostic: %s' % dict(sorted(collections.Counter(o[3] for o in sel).items())))
        print('     exit 0: %s' % [o[0] for o in sel if o[2] == 0])
        print('     exit 2: %s' % [o[0] for o in sel if o[2] == 2])
for o in out:
    if o[0].startswith('C17') or o[0] in ('C18', 'C24', 'C23'):
        print('  %-7s %-5s exit %d | %s | %s' % (o[0], o[1], o[2], o[4][:110], o[5][:150]))
