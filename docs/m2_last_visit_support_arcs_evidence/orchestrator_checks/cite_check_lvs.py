#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): the session's OWN check of the tagged quotations of a
text (independent of the subagent's quotation checker: it shares no code with it). A tagged quotation is
  «text»[M2:<repository path>:<n>]   or   «text»[M2:<path>:<n>-<m>]   or   «text»[K:<n>]   or   «text»[C:<n>]
or the same with the text between backticks instead of guillemets. M2 = the file in the working tree of the
repository; K = the session's frozen copy of the commission (93 lines); C = the verbatim record of the commission in
the repository (the tag form of the report). The quotation, white space collapsed, must
occur in the named line (or in the named lines joined by single spaces), white space collapsed. A tag whose path is
closed (a Replay module) or lies outside the repository is refused. Prints every quotation that is NOT found, the
counts by source, and the tags that follow no quotation. Reads only.
usage: python3 -I cite_check_lvs.py <text file>"""
import collections, os, re, sys
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
K = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_open/commission_lvs.txt'
C = REPO + 'docs/m2_last_visit_support_arcs_instruction_verbatim.md'
norm = lambda s: re.sub(r'\s+', ' ', s).strip()
t = open(sys.argv[1], encoding='utf-8').read()
TAG = r'\[(M2:[^\]\s:]+|K|C):(\d+)(?:[-–](\d+))?\]'
pat = re.compile(r'(?:«([^«»]*)»|`([^`]*)`)\s*' + TAG)
cache = {}


def lines_of(src):
    if src not in cache:
        if src == 'K':
            p = K
        elif src == 'C':
            p = C
        else:
            rel = src[3:]
            assert not rel.startswith('/') and '..' not in rel.split('/'), 'path leaves the repository: ' + rel
            assert 'Replay' not in rel, 'closed module: ' + rel
            p = REPO + rel
        cache[src] = open(p, encoding='utf-8').read().split('\n') if os.path.isfile(p) else None
    return cache[src]


n = ok = 0
by = collections.Counter()
bad = []
for m in pat.finditer(t):
    q = m.group(1) if m.group(1) is not None else m.group(2)
    src, a, b = m.group(3), int(m.group(4)), int(m.group(5) or m.group(4))
    n += 1
    L = lines_of(src)
    if L is None:
        bad.append(('NO SUCH FILE', src, a, b, q)); continue
    if not (1 <= a <= b <= len(L)):
        bad.append(('LINE OUT OF RANGE (file has %d lines)' % len(L), src, a, b, q)); continue
    hay = norm(' '.join(L[a - 1:b]))
    if norm(q) and norm(q) in hay:
        ok += 1; by[src] += 1
    else:
        bad.append(('NOT IN THE NAMED LINE(S)', src, a, b, q))
alltags = len(re.findall(TAG, t))
print('text: %d bytes | tags: %d | tagged quotations (guillemets or backticks directly before a tag): %d | found in the named line(s): %d' % (
    len(t.encode()), alltags, n, ok))
print('tags that follow no quotation: %d' % (alltags - n))
for m in re.finditer(TAG, t):
    pre = t[max(0, m.start() - 2):m.start()]
    if not re.search(r'[»`]\s*$', t[max(0, m.start() - 3):m.start()]):
        print('   bare tag %s after ...%s' % (m.group(0), norm(t[max(0, m.start() - 70):m.start()])))
for k, v in sorted(by.items()):
    print('   %3d  %s' % (v, k))
for why, src, a, b, q in bad:
    print('** %s: %s:%d%s | %s' % (why, src, a, '' if a == b else '-%d' % b, norm(q)[:150]))
print('guillemet quotations without a tag directly after them: %d' % len([1 for m in re.finditer(r'«[^«»]*»(?!\s*\[(?:M2:|K:|C:))', t)]))
for m in list(re.finditer(r'«[^«»]*»(?!\s*\[(?:M2:|K:|C:))', t))[:12]:
    print('   untagged: %s' % norm(m.group(0))[:120])
