#!/usr/bin/env python3
"""Orchestrator: independent citation check of a paper-audit text. For every tag [M5:<path>:<line>],
[M2:<path>:<line>], [CM:commission_gci.txt:<line>]: the file must exist and have that line; if a backticked text
immediately precedes the tag, that text (whitespace-normalised) must be a substring of the tagged line
(whitespace-normalised). Closed Replay modules are refused. Usage: python3 -I cite_check_orch.py <audit.md>"""
import re, sys, os
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
BASE = {'M5': SP + '/gci_sources/m5/research/', 'M2': REPO + '/', 'CM': SP + '/gci_inputs_open/'}
CLOSED = re.compile(r'BlankReplay(Candidates|Correspondence|Coverage|Observation|State)|ReplayTraversal')
text = open(sys.argv[1], encoding='utf-8').read()
norm = lambda s: re.sub(r'\s+', ' ', s).strip()
tag = re.compile(r'\[(M5|M2|CM):([^\]\s:]+(?::[^\]\s:]+)*?):(\d+)\]')
cache = {}
n = quoted = fails = 0
kinds = {}
files = set()
for m in tag.finditer(text):
    n += 1
    kind, path, line = m.group(1), m.group(2), int(m.group(3))
    kinds[kind] = kinds.get(kind, 0) + 1
    if CLOSED.search(path):
        print('REFUSED closed module', path); fails += 1; continue
    full = BASE[kind] + path
    files.add((kind, path))
    if full not in cache:
        cache[full] = open(full, encoding='utf-8').read().split('\n') if os.path.isfile(full) else None
    lines = cache[full]
    if lines is None:
        print('MISSING FILE', kind, path); fails += 1; continue
    if not (1 <= line <= len(lines)):
        print('LINE OUT OF RANGE', kind, path, line); fails += 1; continue
    before = text[:m.start()].rstrip()
    q = re.search(r'`([^`]+)`$', before)
    if q:
        quoted += 1
        if norm(q.group(1)) not in norm(lines[line - 1]):
            fails += 1
            print('QUOTE NOT ON LINE %s:%s:%d | %r' % (kind, path, line, norm(q.group(1))[:110]))
print('tags: %d %s | with a quotation: %d | distinct files: %d | failures: %d' % (n, kinds, quoted, len(files), fails))
