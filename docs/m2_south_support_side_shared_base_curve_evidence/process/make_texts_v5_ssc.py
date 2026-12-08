#!/usr/bin/env python3
"""Orchestrator (ssc): the fifth version of the evidence README, from the fourth version by replacements that must
each match exactly once: F1 and F2 take over, word for word, the two sentences that the subagent's reading of Phase
6c gave; T7 and T8 are the session's own changes (the work went on a day later). The commit message stays at its
third version.
Writes evidence_README_v5.md in review_ssc/ (it may not exist) and prints, for each replacement, its label and the
first line number of the fourth version that it changes.
usage: python3 -I make_texts_v5_ssc.py"""
import hashlib, os, sys

R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'

README = [
 ('T7', "the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT: a time from 22:43 to\n"
        "23:59 is of 2026-12-06, a time from 00:00 on is of 2026-12-07.\n",
        "the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT: a time from 22:43 to\n"
        "23:59 is of 2026-12-06, a time from 00:00 on is of 2026-12-07. A time of 2026-12-08 is written with its date.\n"),
 ('T8', "- **The author** issued the commission as one pasted text.\n",
        "- **The author** issued the commission as one pasted text. A usage limit stopped the session when the subagent's\n"
        "  hand-back of Phase 6c arrived (04:22:47); the author's typed word \"continue\" started it again (22:40:04 on\n"
        "  2026-12-08). By the two records neither the session nor the subagent made a tool call in between.\n"),
 ('F1', "  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b,\n"
        "  whose output is not placed, has neither gap and found no name that is not provided. The session's own check of\n"
        "  the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.\n",
        "  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b, of\n"
        "  which neither the script nor the output is placed, has neither gap and found no name that is not provided. The\n"
        "  session's own check of the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.\n"),
 ('F2', "  what it places left out files that this README cites (item 33). Its later readings, of changed passages only,\n"
        "  are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the report's\n"
        "  third version (item 36). The session's decisions on every finding of these readings are in\n"
        "  `process/session_decisions_on_readings.txt`.\n",
        "  what it places left out files that this README cites (item 33). The subagent's later readings, of changed\n"
        "  passages only, are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the\n"
        "  report's third version (item 36). The session's decisions on every finding of these readings are in\n"
        "  `process/session_decisions_on_readings.txt`.\n"),
]

s = open(R + 'evidence_README_v4.md', encoding='utf-8').read()
first = s
dst = 'evidence_README_v5.md'
assert not os.path.exists(R + dst), dst + ' exists already'
for label, a, b in README:
    assert s.count(a) == 1 and first.count(a) == 1, (label, s.count(a), first.count(a), a[:60])
    line = first[:first.index(a)].count('\n') + 1
    s = s.replace(a, b)
    print('   %-6s first changed line of the fourth version: %d | lines %d -> %d' % (label, line, a.count('\n'), b.count('\n')))
long_ = [(i + 1, len(l)) for i, l in enumerate(s.split('\n')) if len(l) > 118 and not l.startswith('|')]
print('%s: %d lines, %d bytes, sha256 %s | lines over 118 (table rows apart): %s'
      % (dst, s.count('\n'), len(s.encode()), hashlib.sha256(s.encode()).hexdigest(), long_))
if long_:
    print('NOTHING WRITTEN: a line is over its limit'); sys.exit(1)
open(R + dst, 'w', encoding='utf-8').write(s)
print('written:', dst)
