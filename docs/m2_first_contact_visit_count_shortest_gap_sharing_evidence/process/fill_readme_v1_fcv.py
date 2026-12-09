#!/usr/bin/env python3
"""Orchestrator (fcv): fill the placeholders of evidence_README_DRAFT.md and write evidence_README_v1_unquoted.md
(refuses to overwrite); the commission's quotations are filled afterwards by fill_quotes_fcv.py. Every figure in the
texts below was typed from an output that the session displayed while it wrote this script (after its compaction of
19:19:33 GMT on 2026-12-09); the table is generated from the eight files as they are in the repository when the
script runs. A few sentences of the draft's fixed text are replaced too (the list REPLACE).
usage: python3 -I fill_readme_v1_fcv.py"""
import hashlib, os, re, sys
R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_fcv/'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
src = open(R + 'evidence_README_DRAFT.md', encoding='utf-8').read()
out = R + 'evidence_README_v1_unquoted.md'
assert not os.path.exists(out), 'exists already'

EIGHT = ['docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md',
         'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
         'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
         'scripts/plateau_first_contact_visit_count/KernelAudit.lean',
         'scripts/plateau_first_contact_visit_count/TheoremStatements.lean',
         'scripts/plateau_first_contact_visit_count/check_outputs.py',
         'scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt',
         'scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh']
rows = ['| file | lines | bytes | sha256 |', '|---|---|---|---|']
for f in EIGHT:
    b = open(REPO + f, 'rb').read()
    rows.append('| `%s` | %s | %s | `%s` |' % (f, format(b.count(b'\n'), ','), format(len(b), ','), hashlib.sha256(b).hexdigest()))

FILL = {}
FILL['@@EIGHT_TABLE@@'] = '\n'.join(rows)

FILL['@@TIMES_SENTENCE@@'] = 'Times are GMT on\n2026-12-09 unless a date is given.'

FILL['@@LATER_REHASHES@@'] = 'and after the subagent\'s Phase 4\n(19:22:35)'

FILL['@@PROCESS_PARAGRAPH@@'] = """the session's listing from its copy of the subagent's record
(`orchestrator_checks/subagent_process_commands_output.txt`) shows 34 Bash commands of the subagent that start Lake,
Lean, the verifier or a focused driver, with 38 starts in them, each start with `nice -n 19` in front, and each
command ended before the next began. Thirteen of the 34 were background calls (the two module builds and the
repository build of its Phase 1, the two module builds of its Phase 1b, the driver's development run, the six runs
of items 1 to 6 and the build of item 7); the listing takes the stamp of the completion notice as the end of such a
call. Two of the 38 starts, written through a shell variable, are in the controls command of 17:47:35, which starts
the new driver twice with a destination it must refuse (controls C15 and C16; refused both times,
`subagent/controls/results.txt`). The listing reads the subagent's Bash commands: a process started inside a script
file would not be seen by it. The session's listing of its own commands
(`orchestrator_checks/my_process_commands_output.txt`) shows eight that start Lean, Lake, the exporter or nanoda.
Six are foreground calls, each ended before the next began: the two elaborations of the fixed statements and the
three conformance runs of item 8, and the comparison of compiled files of item 9. Two are background calls, the two
chains of the nanoda check, started at 17:11:58 and at 17:33:18; the listing shows their starts only, and their
ends, 17:14:45 and 17:36:07, are in the check's own step files (`nanoda/README.md`). By the stamps of the two
records no command of one list falls inside a command of the other: the session's ran before the subagent was
launched (16:20 and 16:22; the first message to the subagent is stamped 16:28:16), between the subagent's first
hand-back (17:09:12) and the message of its Phase 1b (17:16:46), between its hand-back of Phase 1c (17:32:18) and
the message of its Phase 2 (17:37:28), and after its hand-back of Phase 3 (18:12:38), before the message of its
Phase 4 (18:26:06)."""

FILL['@@FRESHNESS_SENTENCE@@'] = """The six destinations were fresh: the subagent's listings made before the runs (17:58, in step 0 of its Phase 3 by
its steps log; `subagent/runs_of_record/p3_fresh_a.txt` to `p3_fresh_g5.txt`) show that the verifier's destination
in the checkout and the five scratch destinations did not exist, that the scratch parent was empty and that the
checkout's status had exactly the three entries of the copied files; the new driver refuses a destination that
exists (control C15)."""

FILL['@@SUBAGENT_COMPARISON@@'] = ('the subagent\'s own comparisons, made before the\n   session\'s, are '
                                   '`subagent/runs_of_record/p3_table_fourteen.txt` and, for items 2 to 6, the five other '
                                   '`p3_table_*.txt`\n   files beside it')

FILL['@@SUBAGENT_CONFORM@@'] = """   The subagent's own conformance file holds 22 `example`s: fourteen written by hand under its labels (i) to
   (vii), the binding example among them (v), and the eight fixed propositions, copied by its generator. Its first
   run (17:01:02 to 17:01:03) failed with errors on its own abbreviations and is kept; with a
   `noncomputable section` the file was accepted (17:01:35 to 17:01:36) and again in its Phases 1b and 1c (17:21:39
   to 17:21:40; 17:30:41, in one command with its inventory), by the session's listing of its commands and its
   steps log. The file and its outputs are `subagent/phase1/conform.lean.txt`, `subagent/phase1/conform_out.txt`,
   `subagent/phase1b/conform_out_1b.txt` and `subagent/phase1c/conform_out_1c.txt`; the failed attempt is
   `subagent/phase1/conform_attempt1.lean.txt` with `subagent/phase1/conform_out_attempt1.txt`."""

FILL['@@BUILDS_PARAGRAPH@@'] = """The subagent's builds, by the session's listing of its commands and its steps log
(`subagent/logs/steps_log.txt`; the captured outputs are under `subagent/phase1/`, `subagent/phase1b/` and
`subagent/phase1c/`), every command under `nice -n 19`. In Phase 1: the explicit module build
`lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` (16:51:39 to 16:51:42, exit 0,
`Build completed successfully (182 jobs).`) and an explicit compilation of the placed file with `lake env lean`
(16:55:58 to 16:56:00, exit 0); the explicit module build
`lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (16:57:49 to 16:57:51, exit 0,
`Build completed successfully (187 jobs).`) and an explicit compilation of the placed file (16:59:52 to 16:59:53,
exit 0); then the repository build `lake build` (17:00:06, exit 0, `Build completed successfully (35 jobs).`).
Before it placed each module the subagent had compiled scratch versions of it with `lake env lean`; the first
attempt for the count module failed with one error (its failures log, and section 9 of the report). In Phase 1b,
after the change of two docstring passages of `VisitCount.lean`, again the two module builds (17:20:27 to 17:20:31
and 17:21:12 to 17:21:13) and the two compilations (17:21:08; 17:21:29 to 17:21:30); in Phase 1c, after the change
of three further docstring passages, again a module build and a compilation of each module (two commands, 17:30:14
to 17:30:18 and 17:30:27 to 17:30:29). These last builds wrote the compiled files that every later run replayed. The
repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the session's count), and the default
target of the Lake file is `TurmiteLean`. What compiles the two new modules is therefore the explicit module
builds, the explicit compilations, the focused driver and the session's fresh build of the nanoda check."""

FILL['@@AUTHOR_EVENTS@@'] = (' By the session\'s record no other message of the author\n  reached the session '
                             'during the work.')

FILL['@@OC_LIST@@'] = """  the state check before the subagent's launch (`check_before_launch_output.txt`), after the phases
  (`check_after_phase*_output.txt`) and before the placement (`check_before_final_placement_output.txt`), and the
  digest of the private baseline list (`untracked_list_digest.txt`); the fixed statements and their conformance
  (`targets_fixed.lean.txt`, `targets_fixed_out.txt`, `conform_orch.lean.txt` with its generator, its first
  version, the version and the output of its failed first run and its two final outputs, `pp_compare_output.txt`,
  the two `signatures_vs_targets_output_*.txt`); the comparison of the six helpers proved again, and of the
  top-right hypothesis, with the previous milestone's module (`helpers_and_conjunction_compare_output.txt`, with
  the command as run); the check of the declarations that the two module docstrings cite as inherited against the
  declaring files (`inherited_first_check_output.txt` with its command as run, on the bytes of the first hand-back;
  `inherited_check_output.txt`, by the later tool on the committed bytes, with
  `extra_inherited_look_rows_output.txt` for the one name that it marks; the lists of Lean files that these checks
  read are `lean_files_no_replay.txt` and `lean_files_no_replay_plus_two_new_modules.txt`); the comparison of the
  driver with its model (`driver_vs_model_output.txt`); the session's sample of the driver's checker
  (`my_checker_sample_fcv.py` with its generator and the version of its first run, `my_checker_sample_output_1.txt`
  and `my_checker_sample_output_2_labels_reworded.txt`) and its own run of the checker on the run of record
  (`my_checker_run_on_record_output.txt`); its tabulation of the subagent's controls table (the two
  `subagent_controls_table_*_output.txt` with their commands as run); the script that made the disposable checkout
  and its output (`make_checkout_fcv.sh.txt`, `make_checkout_output.txt`); the checks of the runs
  (`outputs_identity_check_output.txt`, the three `record_run_writes_check_output_*.txt`); the byte comparison of
  the compiled module files (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the
  subagent's record, of the subagent's commands that start Lake, Lean, the verifier or a focused driver
  (`subagent_process_commands_output.txt`) and the like listing of the session's own commands
  (`my_process_commands_output.txt`; the tool's first version, which missed one of them, is kept beside the patched
  one with its output); the listing of the session's commands that name its nanoda work folders
  (`my_nanoda_folder_calls_output.txt`); the listing of the session's own displays of inherited library sources
  (`my_inherited_displays_output.txt`); the subagent's commands that name a repository path in relative form, by
  phase (`relative_paths_by_phase_output.txt`); the compaction marks of the subagent's record
  (`subagent_compaction_marks_output.txt`); the searches for `#eval` and `#reduce` (`no_eval_check_output.txt` and,
  before the placement, `no_eval_check_before_placement_output.txt`); the session's checks of the report as placed
  (`cite_check_output.txt` for its tagged quotations, `decl_cite_check_output.txt` for its declaration citations,
  `main_text_check_output.txt` for its text against the run of record and the session's figures; the files of
  these names that end in `_v<n>.txt` are the same checks of earlier versions); the checks of the subagent's
  staging trees (`check_subagent_stage_*_output.txt`); and the checks of the paths that this README and
  `nanoda/README.md` name (`readme_paths_check_output.txt`, `readme_paths_check_nanoda_output.txt`). The scripts
  that made these outputs are in this folder or in `process/`; the state-check script is not placed (last
  section)."""

FILL['@@PROCESS_LIST@@'] = """  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addendum,
  its review of the report's first version and the versions of this README, of `nanoda/README.md` and of the commit
  message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), the bodies
  of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`), the
  session's clock (`orchestrator_clock.txt`), its script audits of the subagent's record
  (`orchestrator_transcript_audits.txt`; the first output for Phase 1, made before a patch of the audit tool, is
  kept beside it), its own failure list (`my_failures.txt`), its decisions on the subagent's readings of its texts
  (`session_decisions_on_readings.txt`), the subagent's records of its staging (`subagent_staging/`: its list of
  the files it did not place, with reasons, its map and its manifest), the scripts the session used and the commit
  message (`commit_message.txt`). These files end with the placement: the subagent's check of the placed tree, the
  commit and the session's checks after it are reported to the author and cannot be in this folder."""

FILL['@@SUBAGENT_LIST@@'] = """  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each placed copy is closed by a line that
  says where it ends), the files of its first phase (`phase1/`: the build and compile logs, its conformance file
  with its generator, its failed first attempt and both outputs, its inventory, its source scan, its scratch
  versions of the two modules with their compile outputs, and a summary of its check of the tracked files) and of
  its Phases 1b and 1c (`phase1b/`, `phase1c/`: the differences that each round of docstring changes made, in
  `phase1c/` with the two modules as they stood before it and its check of the lap indices, and the builds,
  compilations, conformance, inventory and scan repeated), the driver's development (`driver_development/`: the
  generator, the replacement list, the differences against the model, the development run), the controls
  (`controls/`), the freshness listings, comparisons and state checks of its runs of record (`runs_of_record/`),
  what it prepared for the report and for its staging in Phase 4 and after (`phase4/`, `phase5/`), and under
  `report/` how the report was built and read (the generator and its template, the claims list, the quotation,
  citation and word-count checks, the changes between versions and its readings of the session's texts)."""

FILL['@@CONTROLS_SENTENCE@@'] = """   The subagent's controls (`subagent/controls/results.txt`, 60 rows: 46 runs of the checker, one on a genuine
   copy of the development outputs and 45 on tampered copies; 12 scans of copies of module or driver files; 2 runs
   of the shell driver with a destination it must refuse) behaved as required in 57 rows. The other 3 are report
   items, scans that pass: a copy of each module with a target made private (C17_scan_vc, C17_scan_sg; the checker
   refuses the outputs that lack that target's signature block, C17_check_vc and C17_check_sg) and a copy of
   `VisitCount.lean` to which a public theorem with a target name of the other module was added (C18)."""

FILL['@@CHECK_PHASES_TAIL@@'] = ' and 4'

FILL['@@NO_EVAL@@'] = """   The session's search of 18:14:47 lists the scratch folders it read, the subagent's scratch folder among them (40
   files ending in `.lean`, none with such a line). In those folders exactly six files ending in `.lean` hold such
   a line: copies written by the two runs of the session's sample of the checker as inputs of the Python checker's
   text scan (the literal `(2 : Nat) + 2`, no stage), which refused each (cases U7, U8 and V2, once per run); no
   Lean process was given one of them (`orchestrator_checks/no_eval_check_output.txt`). That search did not read
   the 186 source files of the nanoda snapshot (step 1 of that check refuses a source in which a line begins with
   such a command) or folders made after it; it is repeated before the placement, and
   `orchestrator_checks/no_eval_check_before_placement_output.txt` lists what that run read and found."""

FILL['@@QUOTE_CHECKS@@'] = ('`orchestrator_checks/cite_check_output.txt` and\n   `orchestrator_checks/decl_cite_check_output.txt`, the '
                            'session\'s, and the subagent\'s own under\n   `subagent/report/`')

FILL['@@FAILURES@@'] = """- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 4
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): four
  messages with more than one tool call (one in Phase 1 with two Edit calls on a scratch version of the count
  module; three in Phase 4, one with two read-only Bash calls and two with two Edit calls each on its scratch
  template of the report); two error-flagged tool results (16:45:43 in Phase 1, a Bash command that ran several
  single-file searches and ended with exit status 1, by its log because the last search found nothing; 17:29:24 in
  Phase 1c, an Edit that the harness rejected because the file had not been read first, repeated after a Read);
  ten commands that name a repository path in relative form (in Phase 3 the launch of the verifier, whose
  destination the brief prescribed relative to the checkout, and the five launches of the focused drivers, where
  the brief allowed the scripts' documented form; and four that only append log text, one in Phase 1, one in Phase
  2 and two in Phase 3); one `python3 --version` without `-I` in Phase 2, which runs no script; no command without
  the leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`; one compaction of its
  context, in Phase 3 (the mark in its record is stamped 17:59:30, between its launch of the verifier's run and
  that run's completion notice). Its six Edit calls outside its scratch folder are on the two module files it was
  to write (the docstring changes of Phases 1b and 1c; one of the six is the rejected Edit). Its own logs under
  `subagent/logs/` list its breaches, failed commands and corrections, among them some that these audits do not
  count: a failed first compile attempt and a failed first conformance run in Phase 1, a loop of `diff` commands
  that failed in Phase 2 without an error flag, a Bash command sent before a completion notice in Phase 1b, and
  corrections of times and counts in its own logs and hand-backs. They list the same four messages with more than
  one tool call. They count the relative forms by another rule; section 9 of the report gives both counts as they
  stood when it was written. Each placed copy of its logs is closed by a line that gives the time at which it
  ends; what it logged after that is in its hand-backs.
- **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them:
  the first brief prescribed for a module docstring an inaccurate sentence (that of the two short-gap consequences
  only the one at `v = u + ρ + 4` was new), which the subagent wrote as prescribed and corrected in Phase 1b on the
  session's finding; a note of the first brief named an inherited theorem that the two short gaps do not need,
  found by the subagent; the session's message of Phase 1c gave an incomplete list of the lap indices in
  `VisitCount.lean`, found by the subagent; the first run of its conformance file failed on one of its own
  examples (item 8 above); one search of its own ran over a list of Lean files that was too wide and included
  copies inside earlier evidence folders (every hit it displayed lay under `TurmiteLean/`); it did not run its
  privacy counts on the first brief before sending it (run afterwards: every count 0); its figures for the report's
  first version held three errors, corrected in an addendum (that it had not read the proofs of inherited
  theorems, where it had read inherited sources that hold proofs; a wrong cross-reference; "three rounds" of
  docstring changes where there were two), and the report's first version took two of them over; several of its
  own tools missed something at their first run and were patched, the first versions kept (the audit tool, the
  listing of its own processes, the extraction of hand-backs, the listing of its displays of inherited sources);
  and one of its commands held a second `cd`."""

FILL['@@NOT_IN_EXTRA@@'] = """ Among them: its
status outputs, which name untracked files of the author; the inputs of its controls and the files of the
development destination (digest listings stand for them); the full listings of its five `shasum -c` runs (summaries
stand for them); its copies of the baseline blobs; the drafts and superseded templates of the report; and its
earlier staging trees."""

REPLACE = [
    ("   `EVIDENCE=docs/m2_first_contact_visit_count_parity_outputs nice -n 19 sh <scratch>/fcv_checkout/scripts/verify_parity.sh`.\n",
     "   `EVIDENCE=docs/m2_first_contact_visit_count_parity_outputs nice -n 19 sh\n   <scratch>/fcv_checkout/scripts/verify_parity.sh` (one line).\n"),
    ("""   run the checkout's status had four entries (three for the eight copied files: the module directory, the driver
   directory and the verbatim record; and the destination), and no tracked file differed. What this run shows is what the verifier's own compilations (its 258 `Compiled` lines) and its
   audit drivers check on the checkout's sources, which are the parent commit's tracked files and the eight copied
   ones, with Lake's products taken from the repository's build directory as copied.""",
     """   run the checkout's status had four entries (three for the eight copied files: the module directory, the driver
   directory and the verbatim record; and the destination), and no tracked file differed. What this run shows is
   what the verifier's own compilations (its 258 `Compiled` lines) and its audit drivers check on the checkout's
   sources, which are the parent commit's tracked files and the eight copied ones, with Lake's products taken from
   the repository's build directory as copied."""),
    ("""names as the proof guide) and lines 1 to 260 of `TurmiteLean/Highways/PlateauFirstContact/Bounds.lean`, and later,
  to check citations in the new docstrings, 87 lines of `SharedBaseCurve.lean` and of
  `TurmiteLean/Parity/DecisionDomains.lean` (`orchestrator_checks/my_inherited_displays_output.txt`, which also says
  what that listing does not see).""",
     """names as the proof guide) and lines 1 to 260 of `TurmiteLean/Highways/PlateauFirstContact/Bounds.lean`, and later,
  to check citations in the new docstrings and one sentence of the report, line ranges of `SharedBaseCurve.lean`,
  of `TurmiteLean/Parity/DecisionDomains.lean` and of `TurmiteLean/Parity/Companions.lean`
  (`orchestrator_checks/my_inherited_displays_output.txt` lists them with their line numbers and says what that
  listing does not see)."""),
]
for a, b in REPLACE:
    assert src.count(a) == 1, a[:60]
    src = src.replace(a, b)
for k, v in FILL.items():
    assert src.count(k) == 1, k
    src = src.replace(k, v)
left = re.findall(r'@@[A-Z_]+@@', src)
assert not left, left
open(out, 'w', encoding='utf-8').write(src)
lines = src.split('\n')
print('written:', out.split('/')[-1], '|', len(lines) - 1, 'lines |', len(src.encode()), 'bytes')
print('lines over 120 characters (not quotation placeholders, not table rows):',
      [(i + 1, len(l)) for i, l in enumerate(lines) if len(l) > 120 and not l.lstrip().startswith('{{') and not l.startswith('|')
       and '{{' not in l])
