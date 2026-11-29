#!/usr/bin/env python3
"""Orchestrator (independent inventory, case-mode fallback): every file or folder that a text names between backticks,
against the planned content of the evidence folder (read-only). The planned content is: the session's map (the
listing of stage_iif.py), the subagent's map and its pending list, the fourteen outputs of the production run, and -
with --tree - the files that really lie in the repository's evidence folder now.
usage: python3 -I readme_names_check.py <text> <session listing> <subagent map .tsv> <subagent pending list> [--tree]"""
import os, re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence/'
text = open(sys.argv[1], encoding='utf-8').read()
planned = set()
for l in open(sys.argv[2], encoding='utf-8').read().splitlines():
    if l.startswith(EV): planned.add(l.split('  <-  ')[0][len(EV):])
for f in sys.argv[3:5]:
    for l in open(f, encoding='utf-8').read().splitlines():
        p = l.split('\t')[0]
        if p.startswith(EV): planned.add(p[len(EV):])
RUN = ['toolchain.txt'] + [a + b for a in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_', 'plateau_terminal_sliding_')
                          for b in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + ['plateau_terminal_sliding_kernel_identities.txt']
planned |= set(RUN)
if '--tree' in sys.argv:
    real = set()
    for dp, dn, fn in os.walk(REPO + EV):
        for f in fn: real.add(os.path.relpath(os.path.join(dp, f), REPO + EV))
    print('files in the repository\'s evidence folder now: %d | planned: %d | planned and absent: %d | present and not planned: %d' % (
        len(real), len(planned), len(planned - real), len(real - planned)))
    for p in sorted(planned - real)[:20]: print('   planned, absent:', p)
    for p in sorted(real - planned)[:20]: print('   present, not planned:', p)
    planned = real
dirs = set()
for p in planned:
    parts = p.split('/')[:-1]
    for i in range(len(parts)):
        for j in range(i + 1, len(parts) + 1): dirs.add('/'.join(parts[i:j]) + '/')
tokens = sorted(set(re.findall(r'`([^`\n]+)`', text)))
files = folders = patterns = repo = other = 0
bad = []
for t in tokens:
    if t.startswith(('docs/', 'scripts/', 'TurmiteLean/')):
        repo += 1
        if t.startswith(EV): ok = (t[len(EV):] in planned) or t == EV
        else: ok = os.path.exists(REPO + t) or t in ('docs/m2_independent_inventory_case_mode_fallback_report.md',)
        if not ok: bad.append(('repository path', t))
    elif '…' in t:
        patterns += 1
        rx = re.compile('(^|/)' + '.*'.join(re.escape(x) for x in t.split('…')) + '$')
        n = sum(1 for p in planned if rx.search(p))
        if n == 0: bad.append(('pattern', t))
    elif t.endswith('/'):
        folders += 1
        if t not in dirs and t != '.lake/' and t != 'docs/': bad.append(('folder', t))
    elif re.search(r'\.[A-Za-z0-9]{1,6}$', t) and ' ' not in t:
        files += 1
        if not any(p == t or p.endswith('/' + t) for p in planned):
            if not re.fullmatch(r'\.(lean|olean|ilean|ndjson|sh\.txt|lean\.txt)', t): bad.append(('file', t))
    else:
        other += 1
print('backticked tokens: %d | repository paths %d | name patterns with an ellipsis %d | folders %d | file names %d | others (not names of files) %d' % (
    len(tokens), repo, patterns, folders, files, other))
print('names that match nothing in the planned content: %d' % len(bad))
for kind, t in bad: print('   %s: %s' % (kind, t))
print('others:', [t for t in tokens if not (t.startswith(('docs/', 'scripts/', 'TurmiteLean/')) or '…' in t or t.endswith('/') or (re.search(r'\.[A-Za-z0-9]{1,6}$', t) and ' ' not in t))])
