#!/usr/bin/env python3
"""Orchestrator (agv): make the THIRD versions of three texts of the session from their second versions (the ones
that the subagent read in its Phase 6), after the subagent's second reading (10 findings, all taken):
  evidence_README_DRAFT_v2.md  -> evidence_README_DRAFT_v3.md   (the keyed draft; fill_readme_agv.py fills it)
  commit_message_v2.txt        -> commit_message_v3.txt
  nanoda_README_v2.md          -> nanoda_README_v3.md
The README and the nanoda README are changed by replacements of exact passages (each old passage must occur exactly
once). The commit message is changed by replacing line ranges of its second version, each range asserted by the
first words of its first line and the last words of its last line; the new paragraphs are wrapped by this script at
88 characters, so that the whole body keeps one width (the attribution line, the programme's standing formula, is
not touched). Nothing else is changed. Refuses to overwrite. Text only.
usage: python3 -I patch_texts_v3_agv.py"""
import os, sys, textwrap
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_agv/'
if len(sys.argv) != 1:
    sys.exit(__doc__)


def patch(src, dst, pairs):
    assert not os.path.exists(dst), 'exists already: ' + dst
    t = open(src, encoding='utf-8').read()
    for old, new in pairs:
        assert t.count(old) == 1, (t.count(old), old[:80])
        t = t.replace(old, new)
    open(dst, 'w', encoding='utf-8').write(t)
    print('%s: %d replacements, %d lines, %d bytes' % (os.path.basename(dst), len(pairs), t.count('\n'), len(t.encode())))


def wrap(text, first='', rest=''):
    return textwrap.fill(' '.join(text.split()), width=88, initial_indent=first, subsequent_indent=rest,
                         break_long_words=False, break_on_hyphens=False)


def item(text):
    return wrap(text, '- ', '  ')


# ---------------------------------------------------------------- the evidence README (keyed draft)
readme = [
 # finding 4: the description of subagent/runs_of_record/ left out four of its files
 ("- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and, in\n"
  "  `subagent/runs_of_record/`, its freshness check, comparisons, summaries and comparison script for the runs of\n"
  "  record (the runs' own records are the `_run` folders above)@@SUBAGENT_PARTS@@.\n",
  "- `subagent/`: the subagent's logs, builds, conformance files, inventories, driver development, controls and, in\n"
  "  `subagent/runs_of_record/`, its files for the runs of record, among them the freshness check, the comparisons,\n"
  "  the summaries and the comparison script (the runs' own records are the `_run` folders\n"
  "  above)@@SUBAGENT_PARTS@@.\n"),
 # finding 1: the subagent's reading of inherited files, from its step log
 ("Both read some. The subagent read the\n"
  "  accepted `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` whole in its first phase\n"
  "  (`subagent/logs/steps_log.txt`, line 22) and copied six private helpers from it. The session displayed lines 126\n"
  "  to 260 of that file (the six helpers and the private lemma, statements and proofs) at 22:45:10, before the first\n"
  "  brief, parts of them again at 22:54:56, 23:23:12, 23:32:28 and 2026-12-10 01:22:41, and, with statements it\n"
  "  looked up, lines 250 to 285 of `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (22:47:27) and lines\n"
  "  28 to 46 and 88 to 97 of `TurmiteLean/Parity/Companions.lean` (22:50:50), ranges that hold proof lines too\n",
  "Both read some. By its step log\n"
  "  (`subagent/logs/steps_log.txt`, lines 19 to 43) the subagent read in its first phase the accepted\n"
  "  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`, from which it copied six private helpers,\n"
  "  and `TurmiteLean/TilingConnectivity.lean` whole, and line ranges of twelve other inherited Lean files, some of\n"
  "  which hold proof lines; in its Phase 4 it displayed lines 236 to 256 of the accepted module, the private lemma's\n"
  "  proof, again (`subagent/phase4/p4_source_displays_3.txt`). The report's first two versions and the session's\n"
  "  texts before their third versions named less of this reading (`process/my_failures.txt`, item 24). The session\n"
  "  displayed lines 126 to 260 of the accepted module (the six helpers and the private lemma, statements and proofs)\n"
  "  at 22:45:10, before the first brief, parts of them again at 22:54:56, 23:23:12, 23:32:28 and 2026-12-10 01:22:41,\n"
  "  and, with statements it looked up, lines 250 to 285 of\n"
  "  `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (22:47:27) and lines 28 to 46 and 88 to 97 of\n"
  "  `TurmiteLean/Parity/Companions.lean` (22:50:50), ranges that hold proof lines too\n"),
 # findings 3 and 7: nanoda's limit; the compilations of runs 2 to 5
 ("  Mechanically, the inherited proofs in the import closure of the new modules were checked anew by the session's\n"
  "  fresh build of its 185-module snapshot and by nanoda (`nanoda/README.md`), and the scripts' own `lake env lean`\n"
  "  calls in the runs of record compiled further files anew: 258 `Compiled` lines in run 1, and in run 6 the two\n"
  "  modules of the accepted directory `TurmiteLean/Highways/PlateauFirstContactVisitCount/`, which lie outside that\n"
  "  closure.\n",
  "  Mechanically, the inherited proofs in the import closure of the new modules were checked anew by the session's\n"
  "  fresh build of its 185-module snapshot and, as far as the new constants depend on them, by nanoda\n"
  "  (`nanoda/README.md`). The scripts' own `lake env lean` calls in the runs of record compiled inherited files anew\n"
  "  as well: 258 `Compiled` lines in run 1; six inherited modules in runs 2 to 5, three of them inside that closure\n"
  "  and three outside it; and in run 6 the two modules of the accepted directory\n"
  "  `TurmiteLean/Highways/PlateauFirstContactVisitCount/`, which lie outside it.\n"),
 # finding 2: what was searched for #eval and #reduce among the inherited library sources
 ("  (`orchestrator_checks/scripts_lean_no_eval_output.txt`); the library's inherited sources were searched by\n"
  "  neither party in this milestone. By its own account the session ran no `#eval` and no `#reduce` (the Lean\n"
  "  files it elaborated lie in the folders searched); for the subagent's scans and conduct see the report's\n"
  "  section 9.\n",
  "  (`orchestrator_checks/scripts_lean_no_eval_output.txt`). Of the library's inherited sources, the 183 among the\n"
  "  185 files of the nanoda snapshot passed that step's test of line beginnings, whose list holds both commands\n"
  "  (`nanoda/README.md`, step 1, with the test's limits); run 6's source scan passed on the two modules of the\n"
  "  accepted directory, and the tokens that its checker refuses in a module include both\n"
  "  (`scripts/plateau_first_contact_visit_count/check_outputs.py`); the accepted verifier in run 1 and the drivers\n"
  "  of runs 2 to 5 print source-scan lines of their own (`verify_parity_output.txt` and the captured outputs in the\n"
  "  `_run` folders), and which tokens those scans test the session did not examine. The session made no other\n"
  "  search of the inherited library sources. By its own account the session ran no `#eval` and no `#reduce` (the\n"
  "  Lean files it elaborated lie in the folders searched); for the subagent's scans and conduct see the report's\n"
  "  section 9.\n"),
]
patch(R + 'evidence_README_DRAFT_v2.md', R + 'evidence_README_DRAFT_v3.md', readme)

# ---------------------------------------------------------------- the commit message (by line ranges)
src = R + 'commit_message_v2.txt'
dst = R + 'commit_message_v3.txt'
assert not os.path.exists(dst), 'exists already: ' + dst
L = open(src, encoding='utf-8').read().split('\n')

SECTION6 = wrap(
 "Section 6 of the new report supersedes the wording of two passages of the earlier report "
 "docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md (lines 752 to 755 and 915 to 916 as the "
 "commission names them; the second superseded sentence begins with the last word of line 914) with the "
 "commission's two replacement texts. This is a reporting correction: the earlier report, its manifest and its "
 "control files are unchanged, and so is the inherited verifier.")

DRIVER = wrap(
 "New focused driver (scripts/plateau_all_gap_sharing/, five files): four made from the files of "
 "scripts/plateau_first_contact_visit_count/ by replacements, and the fifth, the expected statements, printed by "
 "Lean. The accepted verifier and the five inherited focused drivers are unchanged. The new driver builds the two "
 "modules, scans their sources, audits every constant they define by defining module with exact kernel identities "
 "and axiom dependencies, captures the two signatures and compares them byte for byte with the expected file.")

ONE_AT_A_TIME = item(
 "by the session's listings of both records the Lean, Lake, verifier and driver processes ran one at a time: none "
 "of the subagent's 26 process-starting calls starts before the end of the one before it, and none of the "
 "session's seven overlaps one of the subagent's;")

INHERITED = wrap(
 "Inherited proofs: neither party verified one by reading. Both read some. The subagent, by its step log, read in "
 "its first phase the accepted ShortestGap.lean, from which it copied the six helpers, and TilingConnectivity.lean "
 "whole, and line ranges of twelve other inherited Lean files, some of which hold proof lines; in its Phase 4 it "
 "displayed the private lemma's proof again. The session displayed lines 126 to 260 of ShortestGap.lean (the six "
 "helpers and the private lemma, with their proofs) before the first brief and parts of them later, and, with "
 "statements it looked up, lines of two other inherited files that hold proof lines too (its figures said until "
 "their second addendum that it had read none). Mechanically, the inherited proofs in the import closure of the "
 "new modules are checked by Lean's kernel in the session's fresh build of the 185-module snapshot, and again by "
 "the nanoda check as far as the new constants depend on them; the scripts' own lake env lean calls in the runs of "
 "record compiled inherited files anew as well (258 Compiled lines in run 1; six inherited modules in runs 2 to "
 "5, three of them inside that closure and three outside it; in run 6 the two modules of the accepted "
 "PlateauFirstContactVisitCount directory, which lie outside it). Seen by neither party: the independent review "
 "that the commission cites. Not re-derived on paper by either party (the subagent by its report): the deductions "
 "of the paper audit docs/m2_larger_gap_first_contact_shared_curve_audit.md. The report's sections on the proofs "
 "are prose; the kernel checks the Lean.")

ITEMS = '\n'.join(item(x) for x in (
 "the session: the first run of its conformance file failed (exit 1) through an import that its generator had "
 "left out; one import line was added and the second run passed;",
 "the session: the first run of its source comparison reported a false difference through the two characters that "
 "end a binder list; the script was corrected and rerun, and the first output is kept;",
 "the session: a clause of its figures said that every step of its nanoda chain ended with status 0, while four of "
 "the chain's ten labelled runs are negative controls that ended with their expected statuses 101, 1, 101 and 101; "
 "the report's first version took the clause over and the later versions correct it;",
 "the session: its figures said that it had read no proof of an inherited theorem, while its record shows the "
 "displays named above; its listing tool had not seen the commands of the first hour; the evidence README's first "
 "version and the report's first two versions took the sentence over, and the later versions correct it;",
 "the session: errors of fact and of precision in the drafts of its evidence README, of its nanoda README and of "
 "this message, found by the subagent's readings before the placement and corrected (process/my_failures.txt, "
 "items 23 and 24);",
 "the subagent: the report's first two versions named, of its reading of inherited files, only statements, "
 "declaration lines and ShortestGap.lean, while its step log shows the reading named above; the session's drafts "
 "took that over; the subagent found it in its Phase 6, and the report's later versions correct it;",
 "the subagent, Phase 1: one message with two Edit calls; a display of lean-toolchain, which was not on its "
 "reading list; the first run of its conformance file and the first run of its inventory file failed on errors of "
 "the scratch files, and corrected copies ran;",
 "the subagent, Phase 2: python3 --version without -I; a loop of diff commands failed and was redone as four "
 "commands;",
 "the subagent, Phase 3: two messages with two Read calls each; 50 Read calls (the session's count; about 50 by "
 "the subagent's log) of its captured output file while run 1 ran, although the harness's launch note said not to "
 "poll it; 13 commands naming a repository path in relative form, none writing to such a path: the launch of run 1 "
 "and the six focused launches, in the forms the brief prescribed, and six comparison commands, each with a folder "
 "argument from which, by its report, its script builds git object names;",
 "the subagent, Phase 4: one message with two Edit calls; two commands naming a repository path in relative form, "
 "one in a list from which it builds git object names and one in a header of its output; its context was compacted "
 "once, after which it re-read the rules and the brief;",
 "the subagent, Phase 5: no failure or breach by its hand-back, and none in the session's audit of that phase;",
 "the subagent, Phase 6: its context was compacted a second time, after which it re-read the rules and the brief; "
 "the report's third version as first generated repeated the understatement above and named a state check that "
 "its logs do not record, and the subagent replaced it by a second generation; the session's audit of that phase "
 "lists no message with more than one tool call, no second cd and no repository path in relative form;",
 "the subagent's logs list further possible breaches of the path rule: bare file names in log text and in labels "
 "of commands, and scratch paths printed in shortened form by displays."))

ranges = [  # (first line, last line, first words of the first line, last words of the last line, new text)
 (41, 45, 'Section 6 of the new report supersedes', 'so is the inherited verifier.', SECTION6),
 (47, 53, 'New focused driver (scripts/plateau_all_gap_sharing/, five files)', 'compares them byte for byte with the expected file.', DRIVER),
 (101, 103, "- by the session's listings of both records", "the subagent's;", ONE_AT_A_TIME),
 (110, 124, 'Inherited proofs: neither party verified one by reading.', 'are prose; the kernel checks the Lean.', INHERITED),
 (150, 175, '- the session: the first run of its conformance file failed', '  of commands.', ITEMS),
]
for a, b, first, last, new in sorted(ranges, reverse=True):
    assert L[a - 1].startswith(first), (a, L[a - 1][:60])
    assert L[b - 1].endswith(last), (b, L[b - 1][-60:])
    assert L[a - 2] == '' or a in (101, 150), (a, 'the line before a paragraph is not empty')
    L[a - 1:b] = new.split('\n')
t = '\n'.join(L)
open(dst, 'w', encoding='utf-8').write(t)
wide = [i + 1 for i, x in enumerate(t.split('\n')) if len(x) > 90]
print('commit_message_v3.txt: %d ranges replaced, %d lines, %d bytes | lines over 90 characters: %r' % (
    len(ranges), t.count('\n'), len(t.encode()), wide))

# ---------------------------------------------------------------- the nanoda README
nanoda = [
 # finding 5: the six classes of the privacy counts, named
 ("wrote them. The session's privacy counts (the names of the author's untracked files and entries, the subagent's\n"
  "agent id, strings shaped like an e-mail address, pasted-content tags) were taken on that trial tree: none of the\n"
  "six classes occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not one\n"
  "of those classes. All are pinned against the manifests\n",
  "wrote them. The session's privacy counts were taken on that trial tree in six classes (exact paths of the\n"
  "author's untracked files; exact names of the author's untracked entries; paths under a directory entry of the\n"
  "author's; the subagent's agent id; strings shaped like an e-mail address; pasted-content tags that carry an id):\n"
  "none of the six occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not\n"
  "one of those classes. All are pinned against the manifests\n"),
]
patch(R + 'nanoda_README_v2.md', R + 'nanoda_README_v3.md', nanoda)
