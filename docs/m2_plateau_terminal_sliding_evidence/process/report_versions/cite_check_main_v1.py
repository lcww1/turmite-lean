#!/usr/bin/env python3
"""cite_check_main_v1.py (Phase 3, Task 1; written by the subagent, Claude Opus 5.5; run with python3 -I).

Checks every tag of A/main_text_v1.md:
  `text`[M2:path:n]    -> text is a substring of line n of REPO/path (the working tree);
  `text`[M2:path:n-m]  -> text is a substring of lines n..m, each stripped of its indentation, joined by single spaces;
  `text`[C:n]          -> text is a substring of line n of the commission copy (71 lines).
Every bracket of the form [M2:<path>:<digits>(-<digits>)] or [C:<digits>] must close a tag, i.e. follow a text in
backticks immediately (no space). Paths must be relative, without '..', and outside the closed Replay modules.
Writes A/cite_check_main_v1_out.txt; reads only the draft, the commission copy and the cited repository files.
"""
import re
import sys
from pathlib import Path

SP = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP / 'pts'
DRAFT = A / 'main_text_v1.md'
COMMISSION = SP / 'pts_inputs_open' / 'commission_pts.txt'
REPO = Path('/Users/liamwelsh/Claude/turmite-lean')
OUT = A / 'cite_check_main_v1_out.txt'

text = DRAFT.read_text(encoding='utf-8')
comm = COMMISSION.read_text(encoding='utf-8').splitlines()
assert len(comm) == 71, len(comm)

TAG = re.compile(r'`([^`\n]+)`(\[(?:M2:([^\]:\s]+):(\d+)(?:-(\d+))?|C:(\d+))\])')
BRACKET = re.compile(r'\[(?:M2:[^\]:\s]+:\d+(?:-\d+)?|C:\d+)\]')

out = ['cite_check_main_v1.py: %s' % DRAFT]
tag_spans = set()
ok = fail = 0
cache = {}
for m in TAG.finditer(text):
    quoted, bracket, path, n, mm, cn = m.groups()
    tag_spans.add(m.span(2))
    lineno = text.count('\n', 0, m.start()) + 1
    if cn is not None:
        k = int(cn)
        src = comm[k - 1] if 1 <= k <= len(comm) else None
        where = 'commission line %d' % k
    else:
        assert not path.startswith('/') and '..' not in path.split('/'), path
        assert 'Replay' not in path, path
        if path not in cache:
            cache[path] = (REPO / path).read_text(encoding='utf-8').splitlines()
        lines = cache[path]
        a = int(n)
        b = int(mm) if mm else a
        if 1 <= a <= b <= len(lines):
            src = lines[a - 1] if a == b else ' '.join(l.strip() for l in lines[a - 1:b])
        else:
            src = None
        where = '%s:%s' % (path, n if not mm else '%s-%s' % (n, mm))
    good = src is not None and quoted in src
    ok += good
    fail += not good
    out.append('%s  draft line %3d  %-70s  `%s`' % ('OK  ' if good else 'FAIL', lineno, bracket, quoted[:90]))
    if not good:
        out.append('      source (%s): %r' % (where, src))

malformed = []
for m in BRACKET.finditer(text):
    if m.span() not in tag_spans:
        malformed.append((text.count('\n', 0, m.start()) + 1, m.group(0)))
for lineno, b in malformed:
    out.append('MALFORMED  draft line %d  %s (not immediately after a text in backticks)' % (lineno, b))

out.append('tags: %d | OK: %d | FAIL: %d | malformed brackets: %d' % (ok + fail, ok, fail, len(malformed)))
out.append('files cited: ' + ', '.join(sorted(cache)) + ' | commission copy: %s' % COMMISSION)
OUT.write_text('\n'.join(out) + '\n', encoding='utf-8')
print('\n'.join(out))
sys.exit(0 if fail == 0 and not malformed else 1)
