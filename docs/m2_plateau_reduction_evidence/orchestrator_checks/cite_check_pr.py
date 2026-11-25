#!/usr/bin/env python3
"""Orchestrator: check every tagged quotation of a correction-section text.

usage: python3 -I cite_check_pr.py <section file>
A quotation is a text in curly quotation marks directly followed by a tag [R:n], [R:n–k] or [CM:n]. [R:..] must be
found in the committed report (lines joined: each line break with the indentation after it read as one space);
[CM:n] in line n of the verbatim record. Also lists every curly-quoted text WITHOUT a tag, and every tag without a
quotation before it. Reads three files, writes nothing."""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
rep = open(REPO + '/docs/m2_growth_clock_integration_report.md', encoding='utf-8').read().split('\n')
rec = open(REPO + '/docs/m2_plateau_reduction_instruction_verbatim.md', encoding='utf-8').read().split('\n')
text = open(sys.argv[1], encoding='utf-8').read()
tagged = list(re.finditer(r'“([^”]*)” \[(R|CM):(\d+)(?:–(\d+))?\]', text))
bad = 0
for m in tagged:
    q, kind, a, b = m.group(1), m.group(2), int(m.group(3)), int(m.group(4) or m.group(3))
    src = rep if kind == 'R' else rec
    assert 1 <= a <= b <= len(src), (kind, a, b)
    lines = src[a - 1:b]
    joined = lines[0] + ''.join(' ' + l.lstrip(' ') for l in lines[1:])
    ok = q in joined
    # for a range, the quotation must really use every line of it
    spans = ok and (a == b or (q not in lines[0] and q not in (' '.join(l.lstrip(' ') for l in lines[1:]))))
    if not ok or not spans:
        bad += 1
        print('FAIL [%s:%d%s] %r' % (kind, a, '' if a == b else '–%d' % b, q[:90]))
print('tagged quotations: %d | failures: %d' % (len(tagged), bad))
all_q = list(re.finditer(r'“([^”]*)”', text))
untagged = [m.group(1) for m in all_q if not re.match(r' \[(R|CM):\d+(–\d+)?\]', text[m.end():m.end() + 16])]
print('curly-quoted texts without a tag: %d' % len(untagged))
for u in untagged:
    print('   %r' % u[:110])
tags = list(re.finditer(r'\[(R|CM):\d+(–\d+)?\]', text))
loose = [t.group(0) for t in tags if not text[:t.start()].endswith('” ')]
print('tags: %d | tags without a quotation directly before: %s' % (len(tags), loose))
print('lines: %d | bytes: %d | begins with an empty line: %s | ends with one line feed: %s | non-ASCII set: %s' % (
    text.count('\n'), len(text.encode()), text.startswith('\n## '), text.endswith('\n') and not text.endswith('\n\n'),
    ''.join(sorted(set(c for c in text if ord(c) > 127)))))
