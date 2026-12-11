#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): read the subagent's table of control results (one line per invocation, fields separated by
' | ': label | exit N | required: ... | first line: ... | command: ...; lines without that shape - the file's
heading lines - are counted and listed, not parsed) and count the rows by the
program the command runs (the checker's `check`, the checker's `scan`, the shell driver), by exit status and by the
rule that begins the diagnostic line. Text only; reads one file, writes nothing.
usage: python3 -I controls_table_neh.py <results.txt>"""
import collections, hashlib, re, sys
b = open(sys.argv[1], 'rb').read()
print('results file: %d bytes, sha256 %s' % (len(b), hashlib.sha256(b).hexdigest()))
rows = [l for l in b.decode('utf-8').split('\n') if l.strip()]
out, other = [], []
for l in rows:
    m = re.match(r'^(\S+) \| exit (\d+) \| required: (.*?) \| first line: (.*) \| command: (.*)$', l)
    if not m:
        other.append(l)
        continue
    name, ex, what, diag, cmd = m.groups()
    if 'check_outputs.py check' in cmd: kind = 'check'
    elif 'check_outputs.py scan' in cmd: kind = 'scan'
    elif re.search(r'verify_plateau_north_edge_history\.sh', cmd): kind = 'shell'
    else: kind = 'other'
    rule = (re.match(r'^(W\d+|scan|verify_plateau_north_edge_history: refused \((\w+)\)|check_outputs\.py)', diag) or [None])[0] or ('pass line' if 'passed' in diag else 'other')
    out.append((name, kind, int(ex), rule, what, diag))
print('lines without the row shape (headings): %d' % len(other))
for l in other:
    print('   %s' % l[:150])
print('rows: %d | distinct names: %d' % (len(out), len(set(o[0] for o in out))))
print('rows whose exit status is the first status named in their required outcome: %d' % sum(1 for o in out if re.match(r'exit %d\b' % o[2], o[4])))
for o in out:
    if not re.match(r'exit %d\b' % o[2], o[4]):
        print('   LOOK: %s exit %d | required: %s' % (o[0], o[2], o[4][:120]))
print('by program:', dict(collections.Counter(o[1] for o in out)))
for k in ('check', 'scan', 'shell', 'other'):
    sel = [o for o in out if o[1] == k]
    if sel:
        print('  %s rows %d: by exit status %s' % (k, len(sel), dict(sorted(collections.Counter(o[2] for o in sel).items()))))
        print('     first word of the diagnostic: %s' % dict(sorted(collections.Counter(o[3] for o in sel).items())))
        print('     exit 0: %s' % [o[0] for o in sel if o[2] == 0])
        print('     exit 2: %s' % [o[0] for o in sel if o[2] == 2])
for o in out:
    if o[0].startswith(('C17', 'C18', 'C15', 'C16', 'C14g')):
        print('  %-34s %-5s exit %d | required: %s | %s' % (o[0], o[1], o[2], o[4][:70], o[5][:120]))
