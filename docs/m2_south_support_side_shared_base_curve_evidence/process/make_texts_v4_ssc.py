#!/usr/bin/env python3
"""Orchestrator (ssc): the fourth version of the evidence README, from the third version by replacements that must
each match exactly once (T5, T6: the session's own changes after the subagent's reading of Phase 6b, which had no
finding on the README). The commit message stays at its third version.
Writes evidence_README_v4.md in review_ssc/ (it may not exist) and prints, for each replacement, its label and the
first line number of the third version that it changes.
usage: python3 -I make_texts_v4_ssc.py"""
import hashlib, os, sys

R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'

README = [
 ('T5', "  Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.\n",
        "  Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.\n"
        "  By its hand-back of Phase 6b, its name checks of `phase5/` and `phase6/` counted a name written without its\n"
        "  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b,\n"
        "  whose output is not placed, has neither gap and found no name that is not provided. The session's own check of\n"
        "  the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.\n"),
 ('T6', "  of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen\n"
        "  findings on the second versions and on the texts beside them, one of them material: the session's listing of\n"
        "  what it places left out files that this README cites (item 33). The session's decisions on the findings of both\n"
        "  readings are in `process/session_decisions_on_readings.txt`.\n",
        "  of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen\n"
        "  findings on the second versions and on the texts beside them, one of them material: the session's listing of\n"
        "  what it places left out files that this README cites (item 33). Its later readings, of changed passages only,\n"
        "  are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the report's\n"
        "  third version (item 36). The session's decisions on every finding of these readings are in\n"
        "  `process/session_decisions_on_readings.txt`.\n"),
]

s = open(R + 'evidence_README_v3.md', encoding='utf-8').read()
first = s
dst = 'evidence_README_v4.md'
assert not os.path.exists(R + dst), dst + ' exists already'
for label, a, b in README:
    assert s.count(a) == 1 and first.count(a) == 1, (label, s.count(a), first.count(a), a[:60])
    line = first[:first.index(a)].count('\n') + 1
    s = s.replace(a, b)
    print('   %-6s first changed line of the third version: %d | lines %d -> %d' % (label, line, a.count('\n'), b.count('\n')))
long_ = [(i + 1, len(l)) for i, l in enumerate(s.split('\n')) if len(l) > 118 and not l.startswith('|')]
print('%s: %d lines, %d bytes, sha256 %s | lines over 118 (table rows apart): %s'
      % (dst, s.count('\n'), len(s.encode()), hashlib.sha256(s.encode()).hexdigest(), long_))
if long_:
    print('NOTHING WRITTEN: a line is over its limit'); sys.exit(1)
open(R + dst, 'w', encoding='utf-8').write(s)
print('written:', dst)
