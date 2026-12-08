#!/usr/bin/env python3
"""Orchestrator (ssc): the sixth version of the evidence README, from the fifth version by ONE replacement that must
match exactly once: F3 takes over, word for word, the sentence that the subagent's reading of Phase 6d gave (the
first of the two that it offered). The commit message stays at its third version.
Writes evidence_README_v6.md in review_ssc/ (it may not exist) and prints the replacement's label and the first line
number of the fifth version that it changes.
usage: python3 -I make_texts_v6_ssc.py"""
import hashlib, os, sys

R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'

README = [
 ('F3', "  what it places left out files that this README cites (item 33). The subagent's later readings, of changed\n"
        "  passages only, are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the\n"
        "  report's third version (item 36). The session's decisions on every finding of these readings are in\n"
        "  `process/session_decisions_on_readings.txt`.\n",
        "  what it places left out files that this README cites (item 33). The subagent's later readings, of changed\n"
        "  passages only, are in its hand-backs from Phase 6b on, and what they showed is in the session's failures list\n"
        "  from item 36 on. The session's decisions on every finding of these readings are in\n"
        "  `process/session_decisions_on_readings.txt`.\n"),
]

s = open(R + 'evidence_README_v5.md', encoding='utf-8').read()
first = s
dst = 'evidence_README_v6.md'
assert not os.path.exists(R + dst), dst + ' exists already'
for label, a, b in README:
    assert s.count(a) == 1 and first.count(a) == 1, (label, s.count(a), first.count(a), a[:60])
    line = first[:first.index(a)].count('\n') + 1
    s = s.replace(a, b)
    print('   %-6s first changed line of the fifth version: %d | lines %d -> %d' % (label, line, a.count('\n'), b.count('\n')))
long_ = [(i + 1, len(l)) for i, l in enumerate(s.split('\n')) if len(l) > 118 and not l.startswith('|')]
print('%s: %d lines, %d bytes, sha256 %s | lines over 118 (table rows apart): %s'
      % (dst, s.count('\n'), len(s.encode()), hashlib.sha256(s.encode()).hexdigest(), long_))
if long_:
    print('NOTHING WRITTEN: a line is over its limit'); sys.exit(1)
open(R + dst, 'w', encoding='utf-8').write(s)
print('written:', dst)
