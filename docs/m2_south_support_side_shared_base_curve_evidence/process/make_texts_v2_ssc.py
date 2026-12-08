#!/usr/bin/env python3
"""Orchestrator (ssc): the second versions of the evidence README and of the commit message, from the first versions
by replacements that must each match exactly once. Each replacement carries the label of the finding of the
subagent's Phase 5 reading that it answers (R = README, C = commit message, S = the session's own change).
Writes evidence_README_v2.md and commit_message_v2.txt in review_ssc/ (neither may exist) and prints, for each
replacement, its label and the first line number it changes.
usage: python3 -I make_texts_v2_ssc.py"""
import hashlib, os, sys

R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'

README = [
 ('R5', "frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the\n"
        "session after the runs: unchanged (`process/briefs/brief_phase4.md` gives the listing of 00:48:14). The snapshot is\n"
        "listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes, sha256\n",
        "frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the\n"
        "session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4 and 5 (02:21:40 and 03:00:46):\n"
        "unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result).\n"
        "The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes, sha256\n"),
 ('S1', "starts. The listing reads the subagent's Bash commands: a process started inside a script file would not be seen by\n"
        "it. The session's listing of its own commands",
        "starts. The listing reads the subagent's Bash commands: a process started inside a script file would not be seen by\n"
        "it. The session's audits by phase (`process/orchestrator_transcript_audits.txt`) apply a rule of their own and count\n"
        "one `lake` command word in Phase 5: it stands in the pattern of a grep (record stamp 02:43:13) and starts nothing.\n"
        "The session's listing of its own commands"),
 ('R1', "   `scripts/plateau_south_support_side/expected_theorem_statements.txt` byte for byte. In this run Lake replayed\n"
        "   the two modules' builds of the subagent's Phase 1b (`Build completed successfully (185 jobs).`); the driver then\n"
        "   compiled each of the two module files anew with `lake env lean` (its two `Compiled` lines), and the audit and\n"
        "   the signatures come from those compilations and from the driver's own two Lean files.\n",
        "   `scripts/plateau_south_support_side/expected_theorem_statements.txt` byte for byte. In this run Lake replayed\n"
        "   the two modules' builds of the subagent's Phase 1b (`Build completed successfully (185 jobs).`). The driver then\n"
        "   compiled each of the two module files anew with `lake env lean` (its two `Compiled` lines); it gives that\n"
        "   command no output file, so these compilations check the two files and write no compiled file. The audit and\n"
        "   the signatures come from the driver's two Lean files, `KernelAudit.lean` and `TheoremStatements.lean`,\n"
        "   elaborated by the same command: they import the two modules as Lake provides them, here as built in Phase 1b.\n"),
 ('R12+R4', "7. **The session's statement checks.** `orchestrator_checks/targets_fixed.lean.txt` (the two propositions, fixed\n"
        "   before the first brief; elaborated once, 22:52:13 to 22:52:17, exit 0) and\n"
        "   `orchestrator_checks/conform_orch.lean.txt`, elaborated with `nice -n 19 lake env lean <file>` at 23:45:46 to\n"
        "   23:45:50 and, after the correction of one docstring line of `SouthSide.lean`, again at 23:56:03 to 23:56:07 (both\n"
        "   exit 0, the two outputs byte-identical). The second file holds eleven `example`s, all accepted: the two fixed\n",
        "7. **The session's statement checks**, each elaborated with `nice -n 19 lake env lean <file>`:\n"
        "   `orchestrator_checks/targets_fixed.lean.txt` (the two propositions, fixed before the first brief; elaborated\n"
        "   once, 22:52:13 to 22:52:17, exit 0) and `orchestrator_checks/conform_orch.lean.txt`, elaborated at 23:45:46 to\n"
        "   23:45:50 and, after the correction of one attribution in a docstring paragraph of `SouthSide.lean` (its lines\n"
        "   66 to 69), again at 23:56:03 to 23:56:07 (both exit 0, the two outputs byte-identical). The second file holds\n"
        "   eleven `example`s, all accepted: the two fixed\n"),
 ('R4', "the two calls, begun at 23:21:00 and 23:25:11). In Phase 1b, after the correction of one docstring line of\n"
        "`SouthSide.lean`, the same again: the two module builds (23:51:55 to 23:51:59 and 23:52:26 to 23:52:29, 183 and 185\n"
        "jobs), the two compilations (23:52:49 to 23:52:50) and the repository build (23:52:57 to 23:52:58, 35 jobs), all\n"
        "exit 0. The repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the session's count), and the\n"
        "default target of the Lake file is `TurmiteLean`. What compiles the two new modules is therefore the explicit module\n"
        "builds, the explicit compilations, the focused driver and the session's fresh build of the nanoda check.\n",
        "the two calls, begun at 23:21:00 and 23:25:11). In Phase 1b, after the correction of one attribution in a\n"
        "docstring paragraph of `SouthSide.lean`, the same again: the two module builds (23:51:55 to 23:51:59 and 23:52:26\n"
        "to 23:52:29, 183 and 185 jobs), the two compilations (23:52:49 to 23:52:50) and the repository build (23:52:57 to\n"
        "23:52:58, 35 jobs), all exit 0. The repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the\n"
        "session's count), and the default target of the Lake file is `TurmiteLean`. What compiles the two new modules is\n"
        "therefore the explicit module builds, the explicit compilations, the focused driver and the session's fresh build\n"
        "of the nanoda check.\n"),
 ('S2', "  re-checked no proof of an inherited theorem: it read the statements that its checks needed and, to check one\n"
        "  sentence of the report, the five-line proof of `succ_mem_walkFootprint`. It has not seen the independent review\n"
        "  that the commission cites: it knows of it only what the commission's first paragraph says.\n",
        "  re-checked no proof of an inherited theorem: it read the statements that its checks needed and, to check one\n"
        "  sentence of the report, the five-line proof of `succ_mem_walkFootprint`; the first lines of some other inherited\n"
        "  proofs came into the same displays, and it drew nothing from them (item K' of\n"
        "  `process/briefs/phase5/session_figures_addendum_1.txt`). It has not seen the independent review that the\n"
        "  commission cites: it knows of it only what the commission's first paragraph says.\n"),
 ('S3', "  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addendum,\n"
        "  its review of the report's first version and the versions of this README,",
        "  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addenda,\n"
        "  its reviews of the report's versions and the versions of this README,"),
 ('R2a', "  of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`), the\n"
        "  session's clock (`orchestrator_clock.txt`), its script audits of the subagent's record\n"
        "  (`orchestrator_transcript_audits.txt`), its own failure list (`my_failures.txt`), its decisions on the subagent's\n"
        "  readings of its texts (`session_decisions_on_readings.txt`), the subagent's records of its staging\n",
        "  of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`; from\n"
        "  Phase 5 on they hold its readings of the session's texts), the session's clock (`orchestrator_clock.txt`), its\n"
        "  script audits of the subagent's record (`orchestrator_transcript_audits.txt`), its own failure list\n"
        "  (`my_failures.txt`), its decisions on the subagent's readings of its texts\n"
        "  (`session_decisions_on_readings.txt`), the subagent's records of its staging\n"),
 ('R2+R6+R7', "- **`subagent/`** holds\n"
        "  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each placed copy is closed by a line that\n"
        "  says where it ends), the files of its first phase (`phase1/`: preflight and state check, the build and compile\n"
        "  logs, its conformance file with its generator and output, its inventory, its source scan, and its first draft of\n"
        "  the second module) and of its Phase 1b (`phase1b/`: the module as first handed back, the difference to the\n"
        "  corrected one, and the builds, conformance, inventory and scan repeated), the driver's development\n"
        "  (`driver_development/`: the generator, the replacement list, the differences against the model, the development\n"
        "  run), the controls (`controls/`), the comparisons and state checks of its runs of record (`runs_of_record/`), what\n"
        "  it prepared for the report in Phase 4 (`phase4/`), and under `report/` how the report was built and read (the\n"
        "  generator and its template, the claims list, the quotation, citation and word-count checks, the changes between\n"
        "  versions and its readings of the session's texts).\n",
        "- **`subagent/`** holds\n"
        "  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each log holds one closing line for each\n"
        "  staging tree that the subagent built, and the last of these lines closes the placed copy), the files of its first\n"
        "  phase (`phase1/`: preflight and state check, the build and compile logs, its conformance file with its generator\n"
        "  and output, its inventory, its source scan, and its first draft of the second module) and of its Phase 1b\n"
        "  (`phase1b/`: the module as first handed back, the difference to the corrected one, and the builds, conformance,\n"
        "  inventory and scan repeated), the driver's development (`driver_development/`: the generator, the replacement\n"
        "  list, the differences against the model, the development run), the controls (`controls/`), the comparisons and\n"
        "  state checks of its runs of record (`runs_of_record/`), the files of its later phases (`phase4/`: preflight and\n"
        "  state check, its reconciliation with the session's figures, its list of log lines with relative forms and the\n"
        "  script that made its first staging tree; `phase5/`: preflight and state check, the script that made its second\n"
        "  staging tree and its check of the names in the session's texts; `phase6/`: the like files of its Phase 6), and\n"
        "  under `report/` how the report was built (the generator and the template of the placed version, the claims\n"
        "  script and its lists, the quotation, citation and word-count checks with their outputs, the differences between\n"
        "  the versions and the texts of the earlier versions). Its readings of the session's texts are not files of their\n"
        "  own: they are in its hand-backs under `process/`.\n"),
 ('R11', "   The subagent's controls (`subagent/controls/results.txt`, 42 rows: 27 runs of the checker on genuine or tampered\n"
        "   copies of the outputs, 13 scans of copies of module or driver files, 2 runs of the shell driver with a destination\n"
        "   it must refuse) behaved as required in 39 rows.",
        "   The subagent's controls (`subagent/controls/results.txt`, 42 rows: 27 runs of the checker on genuine or tampered\n"
        "   copies of the outputs; 13 scans, one of the two genuine modules and the driver's two Lean files (C13) and twelve\n"
        "   of a copy of a module or of a driver file with one change; 2 runs of the shell driver with a destination it must\n"
        "   refuse) behaved as required in 39 rows."),
 ('R8', "The session did not single out the frozen M6\n"
        "   files that the commission names: they are tracked paths of the parent (1,321 lie under `docs/m6_*`) and so lie in\n"
        "   the list of 9,982. The comparison of the commit's tree with the parent's by path, mode and blob is made by the\n"
        "   session after the commit and reported to the author; it cannot be in this folder.\n",
        "The session did not single out the frozen M6\n"
        "   files that the commission names: as far as they are tracked paths of the parent, they lie in the list of 9,982,\n"
        "   of which 1,321 lie under `docs/m6_*`. The comparison of the commit's tree with the parent's by path, mode and\n"
        "   blob is made by the session after the commit and reported to the author; it cannot be in this folder.\n"),
 ('R3+R9+R10', "- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 4\n"
        "  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): five\n"
        "  messages with more than one tool call (one in Phase 2 with two Edit calls on a scratch script; four in Phase 4,\n"
        "  two with two Read calls each on the session's input files and two with two Edit calls each on its scratch\n"
        "  template); no error-flagged tool result, so no call that the harness refused; nine commands that name a\n"
        "  repository path in relative form (three in Phase 1; six in Phase 3, five of them the run commands of items 1 to\n"
        "  5, where the brief allowed the scripts' documented form); one `python3 --version` without `-I` in Phase 2, which\n"
        "  runs no script; no command without the leading `cd`, none with a second `cd`, no git mutation, no network\n"
        "  command, no `rm`; one compaction of its context, in Phase 4 (the mark in its record is stamped 01:05:12). Its\n"
        "  three Write or Edit calls outside its scratch folder are on the two module files it was to write. Its own logs\n"
        "  under `subagent/logs/` list its breaches and failed commands, among them some that these audits do not count,\n"
        "  and they count three messages with more than one tool call where the audits count five; section 9 of the report\n"
        "  sets the two side by side.\n",
        "- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5\n"
        "  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): six\n"
        "  messages with more than one tool call (one in Phase 2 with two Edit calls on a scratch script; four in Phase 4,\n"
        "  two with two Read calls each on the session's input files and two with two Edit calls each on its scratch\n"
        "  template; one in Phase 5 with an Edit of a scratch script and the Bash command that ran it); no error-flagged\n"
        "  tool result, so no call that the harness refused; nine commands that name a repository path in relative form\n"
        "  (the five run commands of items 1 to 5, in Phase 3, where the brief allowed the scripts' documented form; three\n"
        "  that only append log text, two in Phase 1 and one in Phase 3; and one state check of Phase 1 whose filter names\n"
        "  the module directory); one `python3 --version` without `-I` in Phase 2, which the Phase 2 brief prescribed in\n"
        "  that form and which runs no script; no command without the leading `cd`, none with a second `cd`, no git\n"
        "  mutation, no network command, no `rm`; one compaction of its context, in Phase 4 (the mark in its record is\n"
        "  stamped 01:05:12). Its three Write or Edit calls outside its scratch folder are on the two module files it was to\n"
        "  write. Its own logs under `subagent/logs/` list its breaches and failed commands, among them some that these\n"
        "  audits do not count. They list the same six messages with more than one tool call; the two Read pairs of Phase\n"
        "  4 were entered on the session's finding (its conduct log, 02:32:10). They count the relative forms by another\n"
        "  rule; section 9 of the report gives both counts as they stood when it was written.\n"),
 ('S4', "  display command read its list of all archive files where its own rule names the tracked list (item 17); and two\n"
        "  of its own checks had defects that it found on reading their outputs again (items 22 and 23).\n",
        "  display command read its list of all archive files where its own rule names the tracked list (item 17); two of\n"
        "  its own checks had defects that it found on reading their outputs again (items 22 and 23); and the subagent's\n"
        "  reading of Phase 5 showed four false sentences in the first versions of this README and of the commit message,\n"
        "  corrected before the placement (item 28).\n"),
 ('S5', "reason. Among them: its status outputs, which name untracked files of the author; the inputs of\n"
        "its controls and the files of the development destination (digest listings stand for them); and the full listings of\n"
        "its four `shasum -c` runs (summaries stand for them).\n",
        "reason. Among them: its status outputs, which name untracked files of the author; the inputs of\n"
        "its controls and the files of the development destination (digest listings stand for them); the full listings of\n"
        "its four `shasum -c` runs (summaries stand for them); the drafts and superseded templates of the report; and its\n"
        "earlier staging trees.\n"),
]

MESSAGE = [
 ('C2', "  the module, 183 and 185 jobs; lake env lean of each file), in the subagent's first\n"
        "  phase and again after the correction of one docstring line of SouthSide.lean, and the\n"
        "  repository build (35 jobs);\n",
        "  the module, 183 and 185 jobs; lake env lean of each file), in the subagent's first\n"
        "  phase and again after the correction of one attribution in a docstring paragraph of\n"
        "  SouthSide.lean, and the repository build (35 jobs);\n"),
 ('C5', "  +2 slide added and unused; and B at ρ = 4; the driver captures the elaborated\n"
        "  signatures, which equal the expected file byte for byte;\n",
        "  +2 slide added and unused; and B at ρ = 4; the subagent's own conformance file (nine\n"
        "  examples) is accepted too; the driver captures the elaborated signatures, which equal\n"
        "  the expected file byte for byte;\n"),
 ('C4', "Not re-checked by the session: the proofs of the inherited theorems (it read the\n"
        "statements that its checks needed and one five-line proof). Not checked by it: the\n"
        "independent review that the commission cites, which it has not seen; and the paper\n"
        "argument of docs/m2_lower_row_separation_equality_case_report.md §5, which it did not\n"
        "re-derive. The report's sections on the two proofs are prose; the kernel checks the Lean.\n",
        "Not re-checked by either party: the proofs of the inherited theorems. Both read the\n"
        "inherited statements they needed and some inherited proof lines; section 9(e) of the\n"
        "report says which. Not checked by the session: the independent review that the\n"
        "commission cites, which it has not seen; and the paper argument of\n"
        "docs/m2_lower_row_separation_equality_case_report.md §5, which it did not re-derive.\n"
        "The report's sections on the two proofs are prose; the kernel checks the Lean.\n"),
 ('C6', "repository_build_run/) are the subagent's; the fourteen verifier outputs and the files\n"
        "of focused/, focused_f2_f3/, focused_top_right_cell/ and focused_lower_row_separation/\n"
        "were written by the accepted verifier and the four focused drivers in the subagent's\n"
        "runs; the verbatim record",
        "repository_build_run/) are the subagent's; the fourteen verifier outputs were written\n"
        "by the accepted verifier in the subagent's run; the files of focused/, focused_f2_f3/,\n"
        "focused_top_right_cell/ and focused_lower_row_separation/ are the subagent's byte copies\n"
        "of what the four focused drivers wrote into scratch destinations in its runs; the\n"
        "verbatim record"),
 ('C1+C3', "- the subagent, by the session's script audits of its record up to its Phase 4\n"
        "  hand-back: five messages with more than one tool call (its own logs count three);\n"
        "- the subagent, by the same audits: nine commands naming a repository path in relative\n"
        "  form, five of them run commands in the scripts' documented form, which the brief\n"
        "  allowed;\n",
        "- the subagent, by the session's script audits of its record up to its Phase 5\n"
        "  hand-back: six messages with more than one tool call (its own logs list the same six,\n"
        "  two of them entered on the session's finding);\n"
        "- the subagent, by the same audits: nine commands naming a repository path in relative\n"
        "  form: the five run commands in the scripts' documented form, which the brief allowed,\n"
        "  three that only append log text, and one state check whose filter names the module\n"
        "  directory;\n"),
 ('S6', "- the session: two of its own checks had defects that it found on reading their outputs\n"
        "  again (my_failures.txt, items 22 and 23).\n",
        "- the session: two of its own checks had defects that it found on reading their outputs\n"
        "  again (my_failures.txt, items 22 and 23);\n"
        "- the session: the subagent's reading showed four false sentences in the first versions\n"
        "  of the evidence README and of this message, corrected before the placement\n"
        "  (my_failures.txt, item 28).\n"),
]


def apply(src, dst, reps, limit, exempt):
    s = open(R + src, encoding='utf-8').read()
    first = s
    assert not os.path.exists(R + dst), dst + ' exists already'
    for label, a, b in reps:
        assert s.count(a) == 1 and first.count(a) == 1, (label, s.count(a), first.count(a), a[:60])
        line = first[:first.index(a)].count('\n') + 1
        s = s.replace(a, b)
        print('   %-10s first changed line of the first version: %d | lines %d -> %d' % (label, line, a.count('\n'), b.count('\n')))
    long_ = [(i + 1, len(l)) for i, l in enumerate(s.split('\n')) if len(l) > limit and not exempt(l)]
    open(R + dst, 'w', encoding='utf-8').write(s)
    print('%s: %d lines, %d bytes, sha256 %s | lines over %d (table rows and trailer lines apart): %s'
          % (dst, s.count('\n'), len(s.encode()), hashlib.sha256(s.encode()).hexdigest(), limit, long_))


apply('evidence_README_v1.md', 'evidence_README_v2.md', README, 118, lambda l: l.startswith('|'))
apply('commit_message_v1.txt', 'commit_message_v2.txt', MESSAGE, 89, lambda l: l.startswith('Attribution:'))
