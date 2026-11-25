#!/usr/bin/env python3
"""Orchestrator: the completion record's fourth version = the third version (the one the author authorised by hash)
with the update the author asked for: the harness's refusal and its resolution, distinguished from the earlier
ordinary file-permission error. Every edit is asserted to apply exactly once; everything else stays byte-identical.
Second state of this script: after the subagent's last reading of the update it gives five phrases their exact form
(the source of the 0444 mode; "no further repository write"; the three rounds of Phase B) and adds the subagent's
breach B6 and one closing sentence.
Usage: python3 -I make_record_v4.py <v3 in> <v4 out>"""
import sys, hashlib, difflib
src, out = sys.argv[1], sys.argv[2]
t = open(src, encoding='utf-8').read()
assert hashlib.sha256(t.encode()).hexdigest() == '5b2c2a5027cf4d433ea9fcaae7d9fbbae2a0b4417888c291452569f5e9f1b14f'
v3 = t
def once(t, old, new):
    assert t.count(old) == 1, ('count', t.count(old), old[:70])
    return t.replace(old, new)
# 1. section 1, the session's part
t = once(t, """  focused nanoda audit; wrote its own sealed view of the paper audit before the subagent's pass; drafted sections
  1, 2 and 5 of the report and this record; assembled the report by script.""",
"""  focused nanoda audit; wrote its own sealed view of the paper audit before the subagent's pass; drafted sections
  1, 2 and 5 of the report and this record; assembled the report by script; and, after the author's explicit
  authorisation of 25 November (section 5, item (f)), placed the last three corrections and made the commit.""")
# 2. section 1, the subagent's phase B
t = once(t, """the audit text of the report's sections 3 and 4); B (final placement, checks, staging and the commit).""",
"""the audit text of the report's sections 3 and 4); B (final placement and checks, in three rounds; it stopped at
  the harness's refusal described in section 5, item (f), and neither staged nor committed).""")
# 3. section 2, the course of the work
t = once(t, """- 00:01–00:48 Phase D pass 1 (blind); 00:53–01:06 pass 2 (reconciliation). Then assembly and Phase B.""",
"""- 00:01–00:48 Phase D pass 1 (blind); 00:53–01:06 pass 2 (reconciliation). Then assembly.
- 01:13–01:44 Phase B, by the subagent: placement and checks (first round); placement of the first corrections
  to the session's text (second round); at 01:44:43, at the first write of its third round, the harness refused
  its replacement of the report. 01:48 the session asked the author; 06:20 the author's explicit authorisation;
  06:22 the three corrections placed by the session; then the logs, the citation checks and the inventory
  refreshed, the final checks repeated, and the commit made by the session.""")
# 4. section 5, a new item (f) after item (e)
t = once(t, """marking of the corrections in the assembly script). All were corrected before the commit; each correction to
  the report is named in a comment of `paper_audit/assemble_report.py`.""",
"""marking of the corrections in the assembly script). All were corrected before the commit; each correction to
  the report is named in a comment of `paper_audit/assemble_report.py`. (f) **Two different refusals** occurred
  while corrected files were being placed; they are of different kinds. *First, an ordinary file-permission error
  of the operating system* (01:36:45; the subagent's F9): its `cp` of the second version of the report over the
  placed first version failed with "Permission denied", because the placed file had mode 0444: the session had
  made its own copy of the file read-only, and `cp` keeps the source's mode for a new file. Nothing was changed;
  the subagent made the two placed documents writable (`chmod u+w`, each alone in its command) and repeated the
  copy. No permission setting of the
  harness was involved. *Second, a rejection by the harness's permission check* (01:44:43; the subagent's H9):
  its `cp` of the third version of the report over the placed second version was not executed, with the reason
  "Destructive or Unwanted Actions". The destination was writable; this was not a file-permission error. The
  subagent did not retry, tried no other way and made no further repository write. The session did not place the
  file itself, changed no permission setting and did not ask the subagent to try again; it asked the author by a
  question dialog (01:48:13), which the author dismissed (01:58:24), and it stopped. *Resolution:* at 06:20:11
  the author explicitly authorised the three reviewed corrections, naming each third version by its SHA-256
  (`process/author_authorisation_verbatim.md`). The session confirmed that the three files had those hashes and
  that the three destinations still held the reviewed second versions, kept the superseded versions as review
  evidence (`superseded_versions/`), and placed the three corrections itself, one `cp` each (06:22:29, 06:22:33,
  06:22:37); none was refused. It then made this update of the record (the third version, which the author had
  authorised by hash, is kept in `superseded_versions/`; `process/make_record_v4.py` shows that nothing else
  changed), refreshed the logs, the citation checks and the evidence inventory, repeated the final checks without
  rerunning Lean or nanoda, staged the explicit paths and made the commit. The subagent took no part in the
  placement of the corrections, the staging or the commit; in its last round it prepared its own log and
  citation-check files in its scratch directory only, and the session placed them. That last reading by the
  subagent found five inexact phrases in this update and in the draft commit message and one omission (its own
  B6); the session corrected them before the commit, and these last corrections were not read again by the
  subagent. `failures_and_reruns.txt` does not mention them, nor one harmless failed part of a command of the
  session in this last phase (an option that this system's `cat` does not have).""")
# 5. the subagent's breaches: B6
t = once(t, """- **Subagent.** Breaches of the brief's conduct rules, all without effect on any file: B1, B4, B5 (a second or
  stray `cd`), B2 (one message with three Read calls, found by the session's audit and not reported in the Phase A
  hand-back), B3 (one message with two Edit calls).""",
"""- **Subagent.** Breaches of the brief's conduct rules, all without effect on any repository file: B1, B4, B5 (a
  second or stray `cd`), B2 (one message with three Read calls, found by the session's audit and not reported in
  the Phase A hand-back), B3 (one message with two Edit calls), B6 (twelve of its scratch files in Phase B carried
  a name that the brief's rule on scratch names excludes; found and reported by the subagent itself).
 """)
open(out, 'w', encoding='utf-8').write(t)
d = list(difflib.unified_diff(v3.split('\n'), t.split('\n'), 'third version', 'fourth version', lineterm='', n=0))
print('fourth version: lines %d, words %d, bytes %d, sha256 %s' % (t.count('\n'), len(t.split()), len(t.encode()), hashlib.sha256(t.encode()).hexdigest()))
print('diff against the third version: %d lines removed, %d added' % (sum(1 for l in d if l.startswith('-') and not l.startswith('---')), sum(1 for l in d if l.startswith('+') and not l.startswith('+++'))))
for l in d:
    if l.startswith('-') and not l.startswith('---'): print('   ' + l[:150])
