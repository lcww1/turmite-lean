#!/usr/bin/env python3
"""Orchestrator (agv): make the SECOND versions of three texts of the session from the versions that the subagent
read in its Phase 5, by replacements of exact passages (each old passage must occur exactly once; nothing else is
changed) — after the subagent's first reading (20 findings) and the session's own correction of its figures (item
K'' of the second addendum):
  evidence_README_DRAFT.md      -> evidence_README_DRAFT_v2.md   (the keyed draft; fill_readme_agv.py fills it)
  commit_message_v1.txt (P5)    -> commit_message_v2.txt
  nanoda_README.md (P5)         -> nanoda_README_v2.md
The commission's two sentences are taken from the frozen copy of the commission by line (asserted), never retyped.
Refuses to overwrite. Text only.
usage: python3 -I patch_texts_v2_agv.py"""
import os, sys, textwrap
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_agv/'
P5 = SP + 'agv_inputs_phase5/'
if len(sys.argv) != 1:
    sys.exit(__doc__)
COMM = open(R + 'commission_agv_source_copy.txt', encoding='utf-8').read().split('\n')
OPEN = 'Proving Visit(c) for every strict-gap pair remains an open problem outside this commission.'
DEFER = 'Defer base-anchor and terminal reachability audits.'
assert OPEN in COMM[25 - 1] and DEFER in COMM[56 - 1]


def patch(src, dst, pairs):
    assert not os.path.exists(dst), 'exists already: ' + dst
    t = open(src, encoding='utf-8').read()
    for old, new in pairs:
        assert t.count(old) == 1, (t.count(old), old[:80])
        t = t.replace(old, new)
    open(dst, 'w', encoding='utf-8').write(t)
    print('%s: %d replacements, %d lines, %d bytes' % (os.path.basename(dst), len(pairs), t.count('\n'), len(t.encode())))


def wrap(text, width, first='', rest=''):
    return textwrap.fill(text, width=width, initial_indent=first, subsequent_indent=rest,
                         break_long_words=False, break_on_hyphens=False)


# ---------------------------------------------------------------- the evidence README (keyed draft)
readme = [
 # finding 2: four files by replacements, the fifth printed by Lean
 ("- A focused driver, `scripts/plateau_all_gap_sharing/` (five files), made from the driver of the previous Lean\n"
  "  milestone by replacements; the verbatim record; the report; this folder.\n",
  "- A focused driver, `scripts/plateau_all_gap_sharing/` (five files): four made from the files of the previous Lean\n"
  "  milestone's driver by replacements, and the fifth, the expected statements, printed by Lean; the verbatim record;\n"
  "  the report; this folder.\n"),
 # finding 4: what stays open and what is deferred, in the commission's words
 ("  hypotheses exists, nor that either side of the equivalence, or the premise of the implication, holds at any pair.\n",
  "  hypotheses exists, nor that either side of the equivalence, or the premise of the implication, holds at any pair.\n"
  + wrap('- Open and deferred, in the commission\'s words: "%s" and "%s"' % (OPEN, DEFER), 116, '', '  ') + '\n'),
 # finding 5: the installed toolchain's version line
 ("   `orchestrator_checks/check_before_launch_output.txt`.\n",
  "   `orchestrator_checks/check_before_launch_output.txt`. The version line of the installed toolchain is the\n"
  "   subagent's (`lake env lean --version` in its step 0: `subagent/logs/steps_log.txt`, lines 13 and 14).\n"),
 # finding 6: the file that holds the commands of the runs
 ("   replay of build products that existed before (`orchestrator_checks/record_run_writes_check_output_*.txt`); the\n"
  "   fresh compilations in the runs are the scripts' own `lake env lean` calls.\n",
  "   replay of build products that existed before (`orchestrator_checks/record_run_writes_check_output_*.txt`); the\n"
  "   fresh compilations in the runs are the scripts' own `lake env lean` calls. The eight command lines as the\n"
  "   subagent submitted them are listed, from the session's copy of its record, in\n"
  "   `orchestrator_checks/runs_of_record_commands_output.txt`.\n"),
 # finding 8: what subagent/runs_of_record/ holds
 ("- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and its\n"
  "  records of the runs of record@@SUBAGENT_PARTS@@.\n",
  "- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and, in\n"
  "  `subagent/runs_of_record/`, its freshness check, comparisons, summaries and comparison script for the runs of\n"
  "  record (the runs' own records are the `_run` folders above)@@SUBAGENT_PARTS@@.\n"),
 # finding 9: process/subagent_staging/
 ("  subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the\n"
  "  commit message as drafted before the commit, and the staging tools.\n",
  "  subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record, the\n"
  "  commit message as drafted before the commit, the staging tools, and, in `process/subagent_staging/`, byte\n"
  "  copies of the map, the manifest and the left-out list of the subagent's last staging tree.\n"),
 # finding 1 (MATERIAL) and the session's own correction K'': inherited proofs
 ("- Nobody re-read the proofs of the inherited theorems. The independent review that the commission cites was seen by\n"
  "  neither party. The session's remark on its example C14 (that its hypothesis cannot hold) is a paper reading, not\n"
  "  checked in Lean.\n",
  "- Inherited proofs. Neither party verified an inherited proof by reading. Both read some. The subagent read the\n"
  "  accepted `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` whole in its first phase\n"
  "  (`subagent/logs/steps_log.txt`, line 22) and copied six private helpers from it. The session displayed lines 126\n"
  "  to 260 of that file (the six helpers and the private lemma, statements and proofs) at 22:45:10, before the first\n"
  "  brief, parts of them again at 22:54:56, 23:23:12, 23:32:28 and 2026-12-10 01:22:41, and, with statements it\n"
  "  looked up, lines 250 to 285 of `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (22:47:27) and lines\n"
  "  28 to 46 and 88 to 97 of `TurmiteLean/Parity/Companions.lean` (22:50:50), ranges that hold proof lines too\n"
  "  (`orchestrator_checks/my_inherited_displays_output.txt` and `my_inherited_displays_structure_output.txt`). The\n"
  "  session's figures said until their second addendum that it had read none (`process/my_failures.txt`, item 20).\n"
  "  Mechanically, the inherited proofs in the import closure of the new modules were checked anew by the session's\n"
  "  fresh build of its 185-module snapshot and by nanoda (`nanoda/README.md`), and the scripts' own `lake env lean`\n"
  "  calls in the runs of record compiled further files anew: 258 `Compiled` lines in run 1, and in run 6 the two\n"
  "  modules of the accepted directory `TurmiteLean/Highways/PlateauFirstContactVisitCount/`, which lie outside that\n"
  "  closure.\n"
  "- The independent review that the commission cites was seen by neither party. The session's remark on its example\n"
  "  C14 (that its hypothesis cannot hold) is a paper reading, not checked in Lean.\n"),
 # finding 7: the scope of the searches for #eval and #reduce
 ("- No `#eval` and no `#reduce` was run; the session's searches for such lines are\n"
  "  `orchestrator_checks/no_eval_check_output.txt` and `no_eval_check_before_placement_output.txt` (three scratch\n"
  "  inputs of the session's Python text scan hold such a line as a test case and were elaborated by nothing).\n",
  "- `#eval` and `#reduce`. The session's searches (`orchestrator_checks/no_eval_check_output.txt` and\n"
  "  `no_eval_check_before_placement_output.txt`) cover the four new Lean files of the repository, the files ending\n"
  "  in `.lean` under the scratch folders that the outputs name, and the scripts of those folders. They found no\n"
  "  such line in a Lean file, except in three scratch inputs of the session's Python text scan, which hold one as a\n"
  "  test case and were elaborated by nothing. They do not cover the nanoda snapshot and the disposable checkout,\n"
  "  which hold copies of tracked sources and of the new files. Of the inherited files, the 30 tracked `.lean` files\n"
  "  under `scripts/`, the drivers' own Lean files among them, hold no such line\n"
  "  (`orchestrator_checks/scripts_lean_no_eval_output.txt`); the library's inherited sources were searched by\n"
  "  neither party in this milestone. By its own account the session ran no `#eval` and no `#reduce` (the Lean\n"
  "  files it elaborated lie in the folders searched); for the subagent's scans and conduct see the report's\n"
  "  section 9.\n"),
]
patch(R + 'evidence_README_DRAFT.md', R + 'evidence_README_DRAFT_v2.md', readme)

# ---------------------------------------------------------------- the commit message
message = [
 # finding 4: six helpers, eight declarations
 ("after the change of the head; its proof here applies the first theorem. Nine helpers\n"
  "are private; eight of them repeat, statement and proof unchanged, private helpers of\n"
  "the accepted ShortestGap.lean, which another module cannot use (two names stand in both\n"
  "new modules). Lean generated three auxiliaries under private helpers' names.\n",
  "after the change of the head; its proof here applies the first theorem. Nine helpers\n"
  "are private; eight of them repeat, statement and proof unchanged, six private helpers\n"
  "of the accepted ShortestGap.lean, which another module cannot use (two of the six stand\n"
  "in both new modules). Lean generated three auxiliaries under private helpers' names.\n"),
 # findings 1 and 2: Shares named; the deferred audits
 ("hypotheses exists, nor that Visit, or the premise of the second theorem, holds at any\n"
  "pair. Open, in the commission's words: \"Proving Visit(c) for every strict-gap pair\n"
  "remains an open problem outside this commission.\"\n",
  "hypotheses exists, nor that Shares or Visit, or the premise of the second theorem, holds\n"
  "at any pair. Open and deferred, in the commission's words:\n"
  + wrap('"%s" and "%s"' % (OPEN, DEFER), 88) + '\n'),
 # finding 3: four files by replacements
 ("New focused driver (scripts/plateau_all_gap_sharing/, five files), made from\n"
  "scripts/plateau_first_contact_visit_count/ by replacements. The accepted verifier and\n",
  "New focused driver (scripts/plateau_all_gap_sharing/, five files): four made from the\n"
  "files of scripts/plateau_first_contact_visit_count/ by replacements, and the fifth, the\n"
  "expected statements, printed by Lean. The accepted verifier and\n"),
 # findings 5 and 6, and the session's own correction K''
 ("Not checked by reading, by either party: the proofs of the inherited theorems. Those in\n"
  "the import closure of the new modules are checked mechanically: by Lean's kernel in the\n"
  "session's fresh build of the 185-module snapshot, and again by the nanoda check as far\n"
  "as the new constants depend on them. Seen by neither party: the independent review that\n"
  "the commission cites. Not re-derived by the session: the deductions of the paper audit\n"
  "docs/m2_larger_gap_first_contact_shared_curve_audit.md. The report's sections on the\n"
  "proofs are prose; the kernel checks the Lean.\n",
  "Inherited proofs: neither party verified one by reading. Both read some: the subagent\n"
  "the accepted ShortestGap.lean whole, from which it copied the six helpers; the session\n"
  "lines 126 to 260 of that file (the six helpers and the private lemma, with their proofs)\n"
  "before the first brief and parts of them later, and, with statements it looked up,\n"
  "lines of two other inherited files that hold proof lines too (its figures said until\n"
  "their second addendum that it had read none). Mechanically, the inherited proofs in the\n"
  "import closure of the new modules are checked by Lean's kernel in the session's fresh\n"
  "build of the 185-module snapshot, and again by the nanoda check as far as the new\n"
  "constants depend on them; the scripts' own lake env lean calls in the runs of record\n"
  "compiled further inherited files anew (258 Compiled lines in run 1; in run 6 the two\n"
  "modules of the accepted PlateauFirstContactVisitCount directory, which lie outside that\n"
  "closure). Seen by neither party: the independent review that the commission cites. Not\n"
  "re-derived on paper by either party (the subagent by its report): the deductions of the\n"
  "paper audit docs/m2_larger_gap_first_contact_shared_curve_audit.md. The report's\n"
  "sections on the proofs are prose; the kernel checks the Lean.\n"),
 # the session's own correction K'' among the failures
 ("  the chain's ten labelled runs are negative controls that ended with their expected statuses 101, 1, 101 and 101;\n"
  "  the report's first version took the clause over and the later versions correct it;\n",
  "  the chain's ten labelled runs are negative controls that ended with their expected statuses 101, 1, 101 and 101;\n"
  "  the report's first version took the clause over and the later versions correct it;\n"
  "- the session: its figures said that it had read no proof of an inherited theorem, while its record shows the\n"
  "  displays named above; its listing tool had not seen the commands of the first hour; the evidence README's first\n"
  "  version and the report's first two versions took the sentence over, and the later versions correct it;\n"),
 # findings 7 and 8: the count attributed; what the relative-path commands are
 ("- the subagent, Phase 3: two messages with two Read calls each; 50 Read calls of its captured output file while\n"
  "  run 1 ran, although the harness's launch note said not to poll it; 13 commands naming a repository path in\n"
  "  relative form (the launch of run 1, the six focused launches and six comparison commands), none writing to\n"
  "  such a path;\n"
  "- the subagent, Phase 4: one message with two Edit calls; two commands naming a repository path in relative form;\n"
  "  its context was compacted once, after which it re-read the rules and the brief;\n",
  "- the subagent, Phase 3: two messages with two Read calls each; 50 Read calls (the session's count; about 50 by\n"
  "  the subagent's log) of its captured output file while run 1 ran, although the harness's launch note said not\n"
  "  to poll it; 13 commands naming a repository path in relative form, none writing to such a path: the launch of\n"
  "  run 1 and the six focused launches, in the forms the brief prescribed, and six comparison commands, each with\n"
  "  a folder argument from which, by its report, its script builds git object names;\n"
  "- the subagent, Phase 4: one message with two Edit calls; two commands naming a repository path in relative form,\n"
  "  one in a list from which it builds git object names and one in a header of its output; its context was\n"
  "  compacted once, after which it re-read the rules and the brief;\n"
  "- the subagent, Phase 5: no failure or breach by its hand-back, and none in the session's audit of that phase;\n"),
]
patch(P5 + 'commit_message_v1.txt', R + 'commit_message_v2.txt', message)

# ---------------------------------------------------------------- the nanoda README
nanoda = [
 # finding 2: absolute paths of the machine in the placed files; the privacy counts
 ("directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). All are pinned against the manifests\n",
  "directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). Files of this folder therefore hold\n"
  "absolute paths of the machine on which the check ran (the repository, the session's scratch workspace, the review\n"
  "directory, the toolchain directory): 25 of its 89 files as staged in a trial of 2026-12-10 — the six of `configs/`,\n"
  "ten of `logs/`, `manifests/tools.sha256`, five of `scripts/` and three of `step_outputs/`. They are kept as the run\n"
  "wrote them. The session's privacy counts (the names of the author's untracked files and entries, the subagent's\n"
  "agent id, strings shaped like an e-mail address, pasted-content tags) were taken on that trial tree: none of the\n"
  "six classes occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not one\n"
  "of those classes. All are pinned against the manifests\n"),
]
patch(P5 + 'nanoda_README.md', R + 'nanoda_README_v2.md', nanoda)
