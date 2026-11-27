#!/usr/bin/env python3
"""Append the pinned clarification to docs/m2_plateau_end_strip_report.md, once.

usage: python3 -I append_once.py            (run alone in its command)
Refuses unless the report is byte-identical to the baseline version and the pinned text has the expected sha256.
Writes by opening the report in append mode; then re-reads it and checks size, exact prefix and exact tail."""
import hashlib
import sys

REPORT = '/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_end_strip_report.md'
PINNED = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/'
          'pfc_inputs_phase2b/append_end_strip_v6_pinned.md')
BASE_SHA = '260de3c37a1e8a8b91a6d0c41cbed078d591b242a8fb6cbbbcfbd975fcb11ee0'
BASE_LEN = 29200
PINNED_SHA = sys.argv[1] if len(sys.argv) > 1 else ''


def sha(b):
    return hashlib.sha256(b).hexdigest()


old = open(REPORT, 'rb').read()
add = open(PINNED, 'rb').read()
assert len(old) == BASE_LEN and sha(old) == BASE_SHA, 'the report is not the baseline version: nothing written'
assert PINNED_SHA and sha(add) == PINNED_SHA, 'the pinned text does not have the sha256 given as argument: nothing written'
assert old.endswith(b'\n') and add.startswith(b'\n## ') and add.endswith(b'\n')
with open(REPORT, 'ab') as f:
    f.write(add)
new = open(REPORT, 'rb').read()
assert new[:BASE_LEN] == old and new[BASE_LEN:] == add
print('appended: %d + %d = %d bytes' % (len(old), len(add), len(new)))
print('sha256 of the first %d bytes: %s (baseline %s)' % (BASE_LEN, sha(new[:BASE_LEN]), BASE_SHA))
print('sha256 of the appended bytes: %s' % sha(new[BASE_LEN:]))
print('sha256 of the report now: %s | lines %d' % (sha(new), new.count(b'\n')))
