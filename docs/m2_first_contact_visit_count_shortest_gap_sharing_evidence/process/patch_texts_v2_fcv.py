#!/usr/bin/env python3
"""Orchestrator: make the second versions of the evidence README and of the commit message, and the next version of
the nanoda README, from the versions the subagent read in Phase 5, by replacing line ranges. Every range is given
with the first words of its first and of its last line, which are asserted; a range that does not match stops the
script and nothing is written. Each output must not exist.

usage: python3 -I patch_texts_v2_fcv.py <which: readme | nanoda | message> <source file> <output file>"""
import sys

README = [
    (45, 47, 'No statement has a hypothesis on the +2 slide', '`focused/plateau_first_contact_visit_count_theorem_statements.txt`.',
     """No statement of the eight has a hypothesis on the +2 slide or on a history label, and none has a lower bound or a
parity hypothesis on ρ. The three shortest-gap statements have no hypothesis on an exchange on the curve of
`⟨c, Side.south⟩` and none on a preselected sharing contact: `y` and `b` in Shares are bound by its two existential
quantifiers. An exchange occurs in the count theorems only: as the two cases of the second, as a hypothesis of the
third and of the fifth (the lap r does not exchange the prescribed cell `y`) and as the conclusion of the fourth.
The statements as Lean printed them are in `focused/plateau_first_contact_visit_count_theorem_statements.txt`."""),
    (86, 89, 'were frozen before the runs of record', '`process/briefs/brief_phase4.md` states the first result).',
     """were frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
session after the runs (18:23:24), after the subagent's Phase 4 (19:22:35) and after its Phase 5 (19:56:24):
unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result);
`MANIFEST.sha256` gives their digests as placed. The snapshot is listed with hashes in"""),
    (96, 97, 'Item 1 was run in a disposable checkout', 'item 9 ran on its isolated snapshot',
     """Item 1 ran on a disposable checkout (below): its command was started from the repository root with the path of the
checkout's copy of the script, and the script changes into the tree in which it lies (line 143 of
`scripts/verify_parity.sh`). Items 2 to 8 were run from the repository root; the nanoda check of
item 9 ran on its isolated snapshot in a scratch folder (`nanoda/README.md`). All ran on the M2. Each command of"""),
    (121, 122, 'Where a path is written `<scratch>`', 'repository, and byte copies are placed here. The commission:',
     """`<scratch>` stands for the session's scratch directory, which lies outside the repository; byte copies of the
runs' outputs and captures are placed in this folder. Items 1 to 7 show the command proper. Each was submitted as
ONE line of the form `cd <repository> && date -u > <start file> && <the command shown> > <capture file> 2>&1; echo
"exit $?" > <end file>; date -u >> <end file>`, with the three files in the subagent's scratch folder. The seven
lines as submitted are in `orchestrator_checks/runs_of_record_commands_output.txt`; the start and end files and
the captures are placed in the `*_run/` folders that the items name (the verifier's capture beside this README),
and the times in the items are those of the start and end files. The commission:"""),
    (143, 145, 'products that existed before the runs:', 'build (`orchestrator_checks/record_run_writes_check_output_*.txt`;',
     """products that existed before the runs: by modification times no file under `.lake` was written during any of them,
in the repository or in the checkout, and in each of the two trees the newest file under `.lake` is of 17:30:28,
the time of the subagent's last module build (the checkout's build directory is a copy that kept the files'
times; `orchestrator_checks/record_run_writes_check_output_*.txt`; in the verifier's captured output 32 Lake job"""),
    (161, 163, "   the subagent's own comparisons, made before the", '   files beside it). In the checkout',
     """   the subagent's own comparisons, made before the session's, are `subagent/runs_of_record/p3_table_fourteen.txt`
   and, beside it, for items 2 to 5 the tables `p3_table_f23.txt`, `p3_table_trc.txt`, `p3_table_lrs.txt` and
   `p3_table_sss.txt`, each against the baseline blobs; `p3_table_fcv.txt` beside them compares the outputs of
   item 6 with those of the driver's development run). In the checkout the run also rewrote six tracked
   `scripts/*/TheoremStatements.lean`"""),
    (174, 174, '   `EVIDENCE=<scratch>/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/', '   `EVIDENCE=<scratch>/focused_f2_f3',
     """   `EVIDENCE=<scratch>/fcv_record/focused_f2_f3 nice -n 19 sh
   scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` (one line)."""),
    (180, 180, '   `EVIDENCE=<scratch>/focused_top_right_cell nice -n 19 sh', '   `EVIDENCE=<scratch>/focused_top_right_cell',
     """   `EVIDENCE=<scratch>/fcv_record/focused_top_right_cell nice -n 19 sh"""),
    (187, 187, '   `EVIDENCE=<scratch>/focused_lower_row_separation nice -n 19 sh', '   `EVIDENCE=<scratch>/focused_lower_row_separation',
     """   `EVIDENCE=<scratch>/fcv_record/focused_lower_row_separation nice -n 19 sh"""),
    (195, 195, '   `EVIDENCE=<scratch>/focused_south_support_side nice -n 19 sh', '   `EVIDENCE=<scratch>/focused_south_support_side',
     """   `EVIDENCE=<scratch>/fcv_record/focused_south_support_side nice -n 19 sh"""),
    (202, 202, '   `EVIDENCE=<scratch>/focused_first_contact_visit_count nice -n 19 sh', '   `EVIDENCE=<scratch>/focused_first_contact_visit_count',
     """   `EVIDENCE=<scratch>/fcv_record/focused_first_contact_visit_count nice -n 19 sh"""),
    (287, 287, 'to 17:30:18 and 17:30:27 to 17:30:29). These last builds wrote', 'to 17:30:18 and 17:30:27 to 17:30:29).',
     """to 17:30:18 and 17:30:27 to 17:30:29). The times of this paragraph are the record's stamps of the calls and of
their results, from the session's listing (`orchestrator_checks/subagent_process_commands_output.txt`); the
subagent's own clock, which its commands wrote as they ran, reads a second later for two of the starts (17:20:28
and 17:30:28, the times that the report gives). These last builds wrote the compiled files that every later run
replayed. The"""),
    (306, 308, '  manifest and the commit message, and placed the files of this folder. It wrote no part',
     "  check (`nanoda/scripts/`), and its findings on the report's versions",
     """  manifest and the commit message, and placed the files of this folder. It wrote no file of the modules, of the
  driver or of the report, but its briefs and messages prescribed or proposed some of their wording: the eight
  statements and their names (the first brief); for the driver, the permitted differences from its model, among
  them a descriptive phrase for the header comments and docstrings (section D4 of the Phase 2 brief); for the
  module docstrings, one sentence of the first brief that was inaccurate (item 5 of `process/my_failures.txt`), the
  text of the two corrections of Phase 1b and proposals for the three of Phase 1c
  (`process/messages_to_subagent.txt`); and, for the report, its findings on the first version, some of which
  propose a wording (`process/briefs/phase5/session_review_of_main_text_v1.txt`). Its Lean files are the statement
  checks of item 8 and the helper programs of the nanoda check (`nanoda/scripts/`). It"""),
    (372, 372, "  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addendum,",
     '  the briefs with their input files',
     """  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their two addenda,"""),
    (393, 395, '  what it prepared for the report and for its staging in Phase 4 and after',
     '  citation and word-count checks, the changes between versions and its readings',
     """  what it prepared for its staging in Phases 4 and 5 (`phase4/`, `phase5/`: its two staging scripts, its summary of
  the controls table, and listings and digests of its preflight and state checks), and under `report/` how the
  report was built: thirteen files, among them the generator, the template of the second version, the claims
  script and list, the quotation, citation and word-count checks on the second version, the report's first version
  and the changes from it to the second. Its readings of the session's texts are not files: they are text of its
  hand-backs, from Phase 5 on (`process/subagent_handback_phase5.txt`)."""),
    (434, 436, "   The subagent's controls (`subagent/controls/results.txt`, 60 rows:", '   of the shell driver with a destination it must refuse)',
     """   The subagent's controls (`subagent/controls/results.txt`, 60 rows: 46 runs of the checker, one on a genuine
   copy of the development outputs and 45 on tampered copies; 12 scans, one of the repository's own two modules
   and two driver files (C13) and 11 of copies of the two modules; 2 runs of the shell driver with a destination
   it must refuse) behaved as required in 57 rows. The other 3 are report"""),
    (452, 453, "   three lists before the subagent's launch, after its Phases 1, 1c, 2, 3 and 4 and before the",
     '   placement: unchanged each time, with no status entry under the 114 directories',
     """   three lists before the subagent's launch, after each of its phases before the placement except Phase 1b (the
   names of the output files give the phases) and before the placement: unchanged each time, with no status entry
   under the 114 directories"""),
    (487, 488, "- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 4",
     '  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): four',
     """- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement; in
  Phase 5 these audits count none of the following): four"""),
    (523, 523, '  and one of its commands held a second `cd`.', '  and one of its commands held a second `cd`.',
     """  one of its commands held a second `cd`; it wrote four clock times into a note of its own before the output that
  gives them was displayed, and a count into its clock from memory (fifteen for thirteen), each corrected in its
  next command; one display in its own tool output showed ten characters of the subagent's harness identifier; and
  the first versions of this README, of `nanoda/README.md` and of the commit message held the inaccuracies that the
  subagent's reading found, two of them material (`process/session_decisions_on_readings.txt`)."""),
    (545, 550, "the author's untracked files. Of the subagent's scratch files, those that", 'earlier staging trees.',
     """the author's untracked files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt`
lists, each with its reason. Among them: its status outputs, which name untracked files of the author; the inputs
of its controls and the files of the development destination (digest listings stand for them); the full listings
of its five `shasum -c` runs (summaries stand for them); its copies of the baseline blobs; the tries, the
superseded templates and the first version's checks of the report; the script and the outputs of its check of the
file names in the session's texts; and its first staging tree."""),
]

NANODA = [
    (8, 9, 'between the two, in two short phases;', 'this directory is of the run of record, except the one output file',
     """between the two, in two short phases; `step_outputs/s01_to_s08_run_command.txt` holds both commands). Everything
that the eight-step chain produced and that is placed in this directory is of its run of record, except the one
output file that is named as the development run's; the later checks named below, two of which read the focused
driver's development output, are placed here too. Each step"""),
]

MESSAGE = [
    (29, 31, 'With v = u + ρ + 3 and a PRESCRIBED cell c that is top-right in the walk footprint', 'its right in its row), and with Shares for',
     """With v = u + ρ + 3 and a PRESCRIBED cell c that is top-right in the half-open walk
footprint between the return times of u and v (c in the footprint, no cell of it above
c, none to its right in its row), and with Shares for"""),
    (42, 44, 'No statement has a hypothesis on the +2 slide, on a history label, on an exchange on a',
     'hypothesis on ρ. The gap theorems keep the hypothesis u < v, which their gap equality',
     """No statement has a hypothesis on the +2 slide or on a history label, and none has a
lower bound or a parity hypothesis on ρ; the three of ShortestGap.lean have none on an
exchange on the curve of ⟨c, Side.south⟩ and none on a preselected sharing contact. The
third and the fifth count theorems assume that the lap u + ρ does not exchange the
prescribed y. The gap theorems keep the hypothesis u < v, which their gap equality"""),
    (53, 55, 'exchange are exactly (1, 2, 1), which removes (0,2,2) and (1,1,2) from the count-only',
     'necessary local condition. Open, in the commission\'s words: "The full strict-gap',
     """exchange are exactly (1, 2, 1). Line 92 of
docs/m2_larger_gap_first_contact_shared_curve_audit.md lists three count triples for a
cell that is such a cell by that audit's paper deductions (its line 90); for that cell
the theorem removes (0,2,2) and (1,1,2). It is a necessary local condition. Open, in
the commission's words: "The full strict-gap"""),
    (79, 79, "  file failed on one example of the session's own (its plumbing), which it corrected;", '  file failed on one example',
     """  file failed on one example of the session's own (its plumbing); the session then
  changed three examples and nothing else (that one, and two that had cited an inherited
  parity theorem which they do not need), and the file was accepted;"""),
    (161, 161, "- the subagent, by the session's script audits of its record up to its Phase 4", '- the subagent, by the session',
     """- the subagent, by the session's script audits of its record up to its Phase 5"""),
    (175, 177, "- the session: its figures for the report's first version held three errors, two of", '  (my_failures.txt, items 23, 24 and 27).',
     """- the session: its figures for the report's first version held three errors, two of
  which that version took over; corrected in an addendum to the figures
  (my_failures.txt, items 23, 24 and 27);
- the session: the first versions of the evidence README, of nanoda/README.md and of
  this message held inaccuracies that the subagent's reading found, two of them
  material; corrected before the placement
  (process/session_decisions_on_readings.txt)."""),
]

SETS = {'readme': (README, 118), 'nanoda': (NANODA, 118), 'message': (MESSAGE, 88)}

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
