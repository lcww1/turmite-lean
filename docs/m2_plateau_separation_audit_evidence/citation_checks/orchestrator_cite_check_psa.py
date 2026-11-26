#!/usr/bin/env python3
"""Orchestrator: check the tagged quotations of a text of this milestone.

usage: python3 -I cite_check_psa.py <text file> [<file for the tag kind R> ...as KIND=path pairs]
A quotation is a text in backticks or in curly quotation marks directly followed by a tag [M2:path:line] (a file of
the repository at the working tree, which for every cited file equals the baseline) or [KIND:line] for a KIND given
on the command line (e.g. G=docs/m2_growth_clock_integration_report.md). The quotation must be a substring of that
line. Closed Replay modules are refused. Reads the named files only; writes nothing."""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
text = open(sys.argv[1], encoding='utf-8').read()
kinds = dict(a.split('=', 1) for a in sys.argv[2:])
cache = {}


def lines_of(rel):
    assert not re.search(r'BlankReplay|ReplayTraversal', rel), rel
    if rel not in cache:
        p = rel if rel.startswith('/') else REPO + rel
        cache[rel] = open(p, encoding='utf-8').read().split('\n')
    return cache[rel]


pat = re.compile(r'(?:`([^`]+)`|“([^”]+)”) \[([A-Za-z0-9]+):(?:([^:\]\s]+):)?(\d+)(?:[–-](\d+))?\]')
n = bad = 0
files = {}
for m in pat.finditer(text):
    q = m.group(1) if m.group(1) is not None else m.group(2)
    kind, path, a, b = m.group(3), m.group(4), int(m.group(5)), int(m.group(6) or m.group(5))
    if kind == 'M2':
        rel = path
    elif kind in kinds and path is None:
        rel = kinds[kind]
    else:
        print('UNKNOWN TAG KIND', m.group(0)[-40:]); bad += 1; continue
    L = lines_of(rel)
    n += 1
    files[rel] = files.get(rel, 0) + 1
    seg = L[a - 1:b]
    joined = seg[0] + ''.join(' ' + s.lstrip(' ') for s in seg[1:]) if seg else ''
    if q not in joined:
        bad += 1
        print('FAIL [%s:%s:%d] %r' % (kind, rel, a, q[:80]))
print('tagged quotations: %d | failures: %d | files cited: %d' % (n, bad, len(files)))
loose = [t for t in re.findall(r'\[(?:M2|' + '|'.join(kinds) + r')[^\]]*\]', text)] if True else []
tagged_spans = sum(1 for _ in pat.finditer(text))
print('tags of these kinds in the text: %d (of them with a quotation directly before: %d)' % (len(loose), tagged_spans))
for rel in sorted(files):
    print('   %3d  %s' % (files[rel], rel))
