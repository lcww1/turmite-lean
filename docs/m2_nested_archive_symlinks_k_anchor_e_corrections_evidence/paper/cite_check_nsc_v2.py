#!/usr/bin/env python3
"""Orchestrator (focused archive guard; component K and anchor E): check the tagged quotations of a text of this milestone.

usage: python3 -I cite_check_nsc.py <text file> [MAP:<repository-relative path>=<absolute path> ...]
A quotation is a text in double backticks, in single backticks or in curly quotation marks, directly followed by a tag
[M2:path:line] or [M2:path:a-b] (a file of the repository working tree; a MAP argument substitutes another file for a
path that does not exist yet), or by a tag [C:line] or [C:a-b] (the commission's 39 lines, the session's extracted copy), or by a tag
[E:path:line] (a file of this milestone's evidence folder; EROOT:<absolute path> names the staged or placed folder).
The quotation must be a substring of the cited line, or of the cited lines each
stripped of its indentation and joined by single spaces. Closed Replay modules are refused. Reads the named files
only; writes nothing. This checks citations; it verifies no proof."""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
text = open(sys.argv[1], encoding='utf-8').read()
maps = dict(a[4:].split('=', 1) for a in sys.argv[2:] if a.startswith('MAP:'))
eroot = next((a[6:] for a in sys.argv[2:] if a.startswith('EROOT:')), None)
cache = {}


def lines_of(rel):
    assert not re.search(r'BlankReplay|ReplayTraversal', rel), rel
    if rel not in cache:
        p = maps.get(rel) or (rel if rel.startswith('/') else REPO + rel)
        cache[rel] = open(p, encoding='utf-8').read().split('\n')
    return cache[rel]


pat = re.compile(r'(?:``(.+?)``|`([^`]+)`|“([^”]+)”) ?\[(?:M2:([^:\]\s]+)|(C)|E:([^:\]\s]+)):(\d+)(?:[–-](\d+))?\]')
COMM = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/review_nsc/commission_nsc_source_copy.txt'
n = bad = 0
files = {}
for m in pat.finditer(text):
    q = next(g for g in m.groups()[:3] if g is not None)
    if m.group(6):
        assert eroot, 'an E tag needs EROOT:<absolute evidence root>'
        rel = eroot.rstrip('/') + '/' + m.group(6)
    else:
        rel = m.group(4) or COMM
    a, b = int(m.group(7)), int(m.group(8) or m.group(7))
    L = lines_of(rel)
    n += 1
    files[rel] = files.get(rel, 0) + 1
    seg = L[a - 1:b]
    joined = ' '.join(s.strip() for s in seg) if len(seg) > 1 else (seg[0] if seg else '')
    if q.strip() not in joined and q not in joined:
        bad += 1
        print('FAIL [%s:%d%s] %r' % (rel, a, '' if a == b else '-%d' % b, q[:90]))
tags = re.findall(r'\[(?:M2:[^\]]*|E:[^\]]*|C:\d+(?:[–-]\d+)?)\]', text)
print('tagged quotations: %d | failures: %d | files cited: %d' % (n, bad, len(files)))
print('tags in the text: %d (of them with a quotation directly before: %d)' % (len(tags), n))
for rel in sorted(files):
    print('   %3d  %s%s' % (files[rel], 'the commission (extracted copy)' if rel == COMM else ('E/' + rel[len(eroot.rstrip('/')) + 1:] + '   (staged evidence)' if eroot and rel.startswith(eroot.rstrip('/') + '/') else rel), '   (mapped)' if rel in maps else ''))
