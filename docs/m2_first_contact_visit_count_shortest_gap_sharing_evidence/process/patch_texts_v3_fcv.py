#!/usr/bin/env python3
"""Orchestrator: make the third versions of the evidence README and of the commit message from the second versions,
which the subagent read in Phase 6, by replacing line ranges. Every range is given with the first words of its first
and of its last line, which are asserted; a range that does not match stops the script and nothing is written. Each
output must not exist.

usage: python3 -I patch_texts_v3_fcv.py <which: readme | message> <source file> <output file>"""
import sys

README = [
    (89, 91, 'were frozen before the runs of record', 'unchanged each time (`process/orchestrator_clock.txt`;',
     """were frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35), after its Phase 5 (19:56:24) and after
its Phase 6b (21:00:50): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md`
states the first result);"""),
    (330, 331, '  (`process/messages_to_subagent.txt`); and, for the report, its findings on the first version',
     '  propose a wording (`process/briefs/phase5/session_review_of_main_text_v1.txt`). Its Lean files',
     """  (`process/messages_to_subagent.txt`); and, for the report, its ten section headings and twelve subsection
  headings, their order and what each section had to contain (`process/briefs/brief_phase4.md`), the session's
  findings on the first version, some of which propose a wording
  (`process/briefs/phase5/session_review_of_main_text_v1.txt`), and the limits of the third and fourth versions
  (`process/briefs/phase6b/brief_fcv_phase6b.md`, `process/briefs/phase6c/brief_fcv_phase6c.md`), among them a
  statement on the report's own versions that the session asked for. The session's Lean files are the statement"""),
    (389, 390, '  `main_text_check_output.txt` for its text against', '  these names that end in `_v<n>.txt`',
     """  `main_text_check_output.txt` for its text against the run of record and the session's figures; the files of
  these names that end in `_v1.txt`, `_v2.txt` and `_v3.txt` are the same checks run on the report's first three
  versions); the checks of the subagent's"""),
    (396, 396, '  the briefs with their input files', '  the briefs with their input files',
     """  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addenda,"""),
    (417, 422, '  what it prepared for its staging in Phases 4 and 5', '  hand-backs, from Phase 5 on',
     """  the files of its Phases 4 and 5 and of its Phases 6 to 6c (`phase4/`, `phase5/`, `phase6/`: its four staging
  scripts, a listing of the top level of its scratch folder, its summary of the controls table, its check of its
  second staging tree, and the digests of its preflight and state checks), and under `report/` how the report was
  built: the generator and its snapshot of values, the template of the fourth version with the scripts that made
  the third and fourth templates, the claims script and list, the quotation, citation and word-count checks on the
  fourth version, the report's first three versions and the changes from each version to the next. Its readings of
  the session's texts are not files: they are text of its hand-backs, from Phase 5 on
  (`process/subagent_handback_phase5.txt`, `process/subagent_handback_phase6.txt`)."""),
    (516, 538, '- **The subagent**, by the session\'s script audits of its record up to the hand-back of Phase 5',
     '  ends; what it logged after that is in its hand-backs.',
     """- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6b
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement; in
  Phase 5 these audits count none of the following): five
  messages with more than one tool call (one in Phase 1 with two Edit calls on a scratch version of the count
  module; three in Phase 4, one with two read-only Bash calls and two with two Edit calls each on its scratch
  template of the report; one in Phase 6b with three Read calls on the report's second version); two
  error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
  single-file searches and ended with exit status 1, by its log because the last search found nothing; 17:29:24 in
  Phase 1c, an Edit that the harness rejected because the file had not been read first, repeated after a Read);
  twelve commands that name a repository path in relative form (in Phase 3 the launch of the verifier, whose
  destination the brief prescribed relative to the checkout, and the five launches of the focused drivers, where
  the brief allowed the scripts' documented form; and six that only append log text, one in Phase 1, one in Phase
  2, two in Phase 3 and two in Phase 6); one `python3 --version` without `-I` in Phase 2, which runs no script; no
  command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`; two
  compactions of its context, in Phase 3 (the mark in its record is stamped 17:59:30, between its launch of the
  verifier's run and that run's completion notice) and in Phase 6 (the mark is stamped 20:08:26). Its six Edit
  calls outside its scratch folder are on the two module files it was
  to write (the docstring changes of Phases 1b and 1c; one of the six is the rejected Edit). Its own logs under
  `subagent/logs/` list its breaches, failed commands and corrections, among them some that these audits do not
  count: a failed first compile attempt and a failed first conformance run in Phase 1, a loop of `diff` commands
  that failed in Phase 2 without an error flag, a Bash command sent before a completion notice in Phase 1b, and
  corrections of times and counts in its own logs and hand-backs. They list the same five messages with more than
  one tool call. They count the relative forms by another rule; section 9 of the report gives both counts as they
  stood when it was written. The report's second version held three errors that the subagent found itself in
  Phase 6, one of them material (a sentence that could be read as saying that the fifth count theorem proves that
  no such cell or pair exists); its re-reading in Phase 6b corrected six further inaccuracies; and the third
  version did not yet list the Phase 6b message with three Read calls, which the subagent found after it had
  generated that version. The report as placed is its fourth version. Each placed copy of its logs is closed by a
  line that gives the time at which it ends; what it logged after that is in its hand-backs."""),
    (553, 557, '  one of its commands held a second `cd`; it wrote four clock times',
     '  subagent\'s reading found, two of them material',
     """  two of its commands held a second `cd` (those that made the inputs folders of Phases 4 and 6 read-only); it
  wrote four clock times into a note of its own before the output that gives them was displayed, and a count into
  its clock from memory (fifteen for thirteen), each corrected in its next command; one display in its own tool
  output showed ten characters of the subagent's harness identifier; the versions of this README, of
  `nanoda/README.md` and of the commit message that the subagent read in Phase 5 (the first, the second and the
  first) held the thirteen inaccuracies that its reading found, two of them material, and the second versions of
  this README and of the commit message, which it read in Phase 6, held nine more, all minor
  (`process/session_decisions_on_readings.txt`); and the session's reading of the report's second version found
  nothing, where the subagent then reported three errors in that version itself (the paragraph above)."""),
    (579, 584, 'the author\'s untracked files. Of the subagent\'s scratch files', 'file names in the session\'s texts; and its first staging tree.',
     """the author's untracked files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt`
lists, each with its reason; that list is of its scratch folder as it stood at its last staging, and what it made
after that (its later checks) is neither placed nor listed: its hand-backs say what those checks showed (the
hand-backs up to the placement are under `process/`). Among the files listed: its status outputs, which name
untracked files of the author; the inputs of its controls and the files of the development destination (digest
listings stand for them); the full listings of its five `shasum -c` runs (summaries stand for them); its copies of
the baseline blobs; the tries, the superseded templates and the checks of the report's earlier versions; the
scripts and the outputs of its checks of the session's texts; and its earlier staging trees."""),
]

MESSAGE = [
    (115, 115, '  directory), and no file under .lake was written;', '  directory), and no file under .lake was written;',
     """  directory), and by modification times no file under .lake was written; the
  compilations inside the runs are"""),
    (161, 161, 'message are the orchestrating session\'s.', 'message are the orchestrating session\'s.',
     """message are the orchestrating session's. The session wrote no file of the modules, of
the driver or of the report; it fixed the eight statements and their names, and its
briefs and messages prescribed or proposed some wording of the module docstrings, of
the driver and of the report (the evidence README says which)."""),
    (167, 173, '- the subagent, by the session\'s script audits of its record up to its Phase 5',
     '  documented form, which the brief allowed, and four that only append log text;',
     """- the subagent, by the session's script audits of its record up to its Phase 6b
  hand-back: five messages with more than one tool call (its own logs list the same
  five);
- the subagent, by the same audits: twelve commands naming a repository path in
  relative form: the launch of the verifier with its destination relative to the
  checkout, as the brief prescribed, the five launches of the focused drivers in the
  scripts' documented form, which the brief allowed, and six that only append log text;"""),
    (184, 187, '- the session: the first versions of the evidence README', '  (process/session_decisions_on_readings.txt).',
     """- the session: the versions of the evidence README, of nanoda/README.md and of this
  message that the subagent read held inaccuracies that its readings found, two of them
  material; corrected before the placement
  (process/session_decisions_on_readings.txt);
- the subagent: the report's second version held three errors, one of them material (a
  sentence that could be read as saying that the fifth count theorem proves that no
  such cell or pair exists); it found them itself in Phase 6 and corrected them, with
  six further inaccuracies, in the third version; the report as placed is its fourth
  version, made because the third did not yet list one breach of its Phase 6b;
- the session: its reading of that second version had found nothing
  (my_failures.txt, item 43)."""),
]

SETS = {'readme': (README, 118), 'message': (MESSAGE, 88)}

if len(sys.argv) != 4 or sys.argv[1] not in SETS:
    sys.exit(__doc__)
reps, width = SETS[sys.argv[1]]
src, out = sys.argv[2], sys.argv[3]
lines = open(src, encoding='utf-8').read().split('\n')
assert lines[-1] == '', 'the source does not end with a line break'
lines = lines[:-1]
n0 = len(lines)
spans = sorted(reps, key=lambda r: -r[0])
for i, (a, b, first, last, new) in enumerate(spans):
    assert i == 0 or b < spans[i - 1][0], 'overlapping ranges'
    assert lines[a - 1].startswith(first), ('first line of range %d-%d' % (a, b), lines[a - 1][:70])
    assert lines[b - 1].startswith(last), ('last line of range %d-%d' % (a, b), lines[b - 1][:70])
    lines[a - 1:b] = new.split('\n')
text = '\n'.join(lines) + '\n'
long = [(k + 1, len(l)) for k, l in enumerate(lines) if len(l) > width]
with open(out, 'x', encoding='utf-8') as f:
    f.write(text)
print('%s: %d ranges replaced | lines %d -> %d | bytes %d | lines longer than %d characters: %s' % (
    sys.argv[1], len(reps), n0, len(lines), len(text.encode('utf-8')), width, long))
