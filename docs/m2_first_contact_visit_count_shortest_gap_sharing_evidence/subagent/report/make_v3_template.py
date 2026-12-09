"""Phase 6b: make the report's third template and the third claims script from the second ones by exact, asserted
replacements (text processing only; starts no process; writes two NEW files, opened with 'x').

Usage: python3 -I make_v3_template.py
Inputs:  A/final/main_text_v2_template.md, A/final/claims_extract_v2.py (unchanged)
Outputs: A/final/main_text_v3_template.md, A/final/claims_extract_v3.py
Each replacement must apply exactly once. The changes of the template are E1, E2 and E3 (the three errors of the
Phase 6 hand-back), E4 to E9 (found in the Phase 6b reading of the second version) and the continuation of 9(d)
(the Phase 6b brief, item 2c); diff_v2_to_v3.txt records every change of the generated text.
"""
import os

A = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'

T_REPL = [
    ('E4 preamble: the three addenda',
     'as corrected and continued by `process/briefs/phase5/session_figures_addendum_1.txt` (an "item" below is one of '
     'theirs)',
     'as corrected and continued by its three addenda, `process/briefs/phase5/session_figures_addendum_1.txt`, '
     '`process/briefs/phase6/session_figures_addendum_2.txt` and `process/briefs/phase6b/session_figures_addendum_3.txt` '
     '(an "item" below is one of theirs)'),
    ('E1 section 3: the excluded hypotheses',
     'No statement has a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` or its negation, a history label, an exchange '
     'on a curve or a chosen contact; y and b in Shares are existential.',
     'No statement has a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` or its negation or on a history label. The '
     'three shortest-gap statements have none on an exchange on the curve of q★ and none on a chosen sharing contact; y '
     'and b in Shares are existential. The third and fifth count theorems assume that the lap r does not exchange their '
     'prescribed y.'),
    ('E2 section 6: no existence claim',
     'The theorem is a necessary local condition: it shows no such cell or pair to exist.',
     'The theorem is a necessary local condition: it does not show that such a cell or such a pair exists.'),
    ('E5 section 7.1: the basis of "Lake compiled nothing"',
     'Lake compiled nothing: every Lake job replayed earlier build products (items F3 and F4), in the repository those',
     'Lake compiled nothing: by modification times no file under `.lake` was written during them, so every Lake job '
     'replayed earlier build products (items F3 and F4), in the repository those'),
    ('E6 section 7.5: the basis of "Lake built nothing in run 1"',
     'Lake built nothing in run 1 and replayed everything; its kernel checks are',
     'Lake built nothing in run 1 and replayed everything: in its captured output 32 lines say `Replayed` and none says '
     '`Built`. Its kernel checks are'),
    ('E3 section 7.5: both halves by modification times',
     'In the checkout, run 1 wrote, outside `.git` and `.lake`, only its fourteen outputs and the six tracked '
     '`scripts/*/TheoremStatements.lean`, unchanged, and nothing under its `.lake`; in the repository, neither run 1 nor '
     'the later runs and the build wrote a file outside `.git` (item F4).',
     'By modification times (item F4), run 1 wrote in the checkout, outside `.git` and `.lake`, only its fourteen outputs '
     'and the six tracked `scripts/*/TheoremStatements.lean`, unchanged, and nothing under its `.lake`; and, by '
     'modification times too, neither run 1 nor the later runs and the build wrote a file in the repository outside '
     '`.git`.'),
    ('E7 section 8: eight state checks of the session',
     "The session's six state checks (2026-12-09 16:27:39 GMT, 2026-12-09 17:15:45 GMT, 2026-12-09 17:36:21 GMT, "
     "2026-12-09 17:54:29 GMT, 2026-12-09 18:14:54 GMT and 2026-12-09 19:12:05 GMT; items G and G') found the three "
     "lists unchanged and nothing staged, with 18, 19, 19, 20, 20 and 20 status entries;",
     "The session's eight state checks (2026-12-09 16:27:39 GMT, 2026-12-09 17:15:45 GMT, 2026-12-09 17:36:21 GMT, "
     "2026-12-09 17:54:29 GMT, 2026-12-09 18:14:54 GMT, 2026-12-09 19:12:05 GMT, 2026-12-09 19:49:25 GMT and "
     "2026-12-09 20:36:21 GMT; items G, G', G'' and G''') found the three lists unchanged and nothing staged, with 18, "
     "19, 19, 20, 20, 20, 20 and 20 status entries;"),
    ('E8 section 9(a): the audits of Phases 1 to 6',
     "by the session's audits of Phases 1 to 4 no command of the subagent named a protected location or mutated git.",
     "by the session's audits of Phases 1 to 6 (items H', H'' and H''') no command of the subagent named a protected "
     "location or mutated git."),
    ('9(d) header (brief 2c)',
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 5 up to this version,",
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6b up to this version,"),
    ('9(d) rows of Phases 6 and 6b (brief 2c)',
     "| 5 | logged 19:42:05 | correction of the name-check script of the reading of the session's texts: names written "
     "relative to a folder of their text were not resolved; rerun |",
     "| 5 | logged 19:42:05 | correction of the name-check script of the reading of the session's texts: names written "
     "relative to a folder of their text were not resolved; rerun |\n"
     "| 6 | logged 20:06:27 | deviation: the phase's first command (20:06:09) wrote two digest files at the top of the "
     "scratch folder, not in the folder that the brief names |\n"
     "| 6 | logged 20:10:53 (mark 20:08:26) | context compaction while the session's texts were being read; the rules and "
     "the brief were read again before the next command |\n"
     "| 6 | logged 20:11:06 | possible deviation: the phase's first call was the digest check of its inputs, where the "
     "session's message asked for the brief to be read first |\n"
     "| 6 | logged 20:11:06 | possible deviation: the status outputs went to the private folder of rule 4, not to the "
     "phase's folder |\n"
     "| 6 | logged 20:32:12 | possible breach: the log text appended by three commands names a repository path in "
     "relative form (the session's audit counts two, item H''') |\n"
     "| 6 | logged 20:32:12 | possible breach: the log text of one command quotes a change-directory command of the "
     "verifier script, as text, not executed |\n"
     "| 6 | logged 20:32:12 | possible deviation: three lines of the steps log note what checks showed, among them the "
     "line numbers of three errors in the report's second version |\n"
     "| 6b | logged 20:43:32 | failure: the step-0 command (20:43:22) called a display program by a path that does not "
     "exist; the digest file had been written and was shown by the next command |"),
    ('9(d) counts (brief 2c)',
     "Counts, by party. Messages with more than one tool call: 4 by the subagent's logs (one in Phase 1, three in Phase "
     "4, none in Phase 5 up to this version) and 4 by the session's audits of Phases 1 to 4 (item H'). Commands with a "
     "second `cd`: 0 by both. Commands with a relative repository path, by the subagent's logs: none in Phases 1 to 2, 4 "
     "and 5 up to this version; in Phase 3",
     "Counts, by party. Messages with more than one tool call: 4 by the subagent's logs (one in Phase 1, three in Phase "
     "4, none in Phases 5, 6 and 6b up to this version) and 4 by the session's audits of Phases 1 to 6 (items H', H'' "
     "and H'''; none in Phases 5 and 6). Commands with a second `cd`: 0 by both; one command of Phase 6 quotes one in "
     "its log text (the subagent's logs). Commands with a relative repository path, by the subagent's logs: none in "
     "Phases 1 to 2, 4, 5 and 6b up to this version; in Phase 3"),
    ('9(d) counts, Phase 6 by the subagent (brief 2c)',
     "the `shasum -c` of the baseline list, log texts described but not counted. By the session's audits:",
     "the `shasum -c` of the baseline list, log texts described but not counted; in Phase 6 three log-text entries. By "
     "the session's audits:"),
    ('9(d) counts, Phases 5 and 6 by the session (brief 2c)',
     "none in Phases 1b, 1c and 4; its test matches no object name and not the `shasum -c`. So the session counts "
     "log-text entries, which the subagent's logs did not count, and the subagent counts the object names and the "
     "baseline list. The session's failures list, `process/my_failures.txt`, held 30 items in its version of Phase 5 "
     "(item J').",
     "none in Phases 1b, 1c, 4 and 5, 2 in Phase 6 (log-text entries of 2026-12-09 20:17:04 GMT and 2026-12-09 20:28:51 "
     "GMT; the third that the subagent counts names `docs/` bare, which the audit's pattern does not match); its test "
     "matches no object name and not the `shasum -c`. So the session counts log-text entries, which the subagent's logs "
     "counted only in Phase 6, and the subagent counts the object names and the baseline list. The session's failures "
     "list, `process/my_failures.txt`, held 43 items in its version of Phase 6b (item J''')."),
    ('E9 section 9(e): the reading of Phase 6b',
     ", and in Phase 4 the declaration lines it cites.",
     ", in Phase 4 the declaration lines it cites, and in Phase 6b, by one grep, lines 52 to 62 and 159 to 164 of "
     "`TurmiteLean/Highways/PlateauFirstContact/Contact.lean`, which hold the definitions of `SinglePass` and "
     "`FirstSinglePass` and the statement and proof of `firstSinglePass_lt`."),
]

C_REPL = [
    ('docstring', '"""Phase 4: list every number', '"""Phase 4, third version for Phase 6b: list every number'),
    ('snapshot values of the third version and run 1 capture',
     "    A + '/final/snapshot_values_v2.txt',\n",
     "    A + '/final/snapshot_values_v3.txt', A + '/record_parity_run.txt',\n"),
    ('the addenda 2 and 3 and the failures list of Phase 6b',
     "    SP + '/fcv_inputs_phase5/session_review_of_main_text_v1.txt', A + '/controls/manifest.tsv',\n",
     "    SP + '/fcv_inputs_phase5/session_review_of_main_text_v1.txt', A + '/controls/manifest.tsv',\n"
     "    SP + '/fcv_inputs_phase6/session_figures_addendum_2.txt', SP + '/fcv_inputs_phase6b/session_figures_addendum_3.txt',\n"
     "    SP + '/fcv_inputs_phase6b/my_failures.txt',\n"),
]


def apply(src, dst, repl):
    with open(src, encoding='utf-8') as f:
        text = f.read()
    for label, old, new in repl:
        n = text.count(old)
        assert n == 1, '%s: %d occurrences in %s' % (label, n, src)
        text = text.replace(old, new)
        print('applied: %s (%+d characters)' % (label, len(new) - len(old)))
    with open(dst, 'x', encoding='utf-8') as f:
        f.write(text)
    print('written %s: %d characters, %d lines' % (dst, len(text), text.count('\n')))


for p in (A + '/record_parity_run.txt', SP + '/fcv_inputs_phase6/session_figures_addendum_2.txt',
          SP + '/fcv_inputs_phase6b/session_figures_addendum_3.txt', SP + '/fcv_inputs_phase6b/my_failures.txt'):
    assert os.path.isfile(p), 'missing source: ' + p
apply(A + '/final/main_text_v2_template.md', A + '/final/main_text_v3_template.md', T_REPL)
apply(A + '/final/claims_extract_v2.py', A + '/final/claims_extract_v3.py', C_REPL)
