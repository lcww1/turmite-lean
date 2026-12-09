"""Phase 6c: make the report's fourth template and the fourth claims script from the third ones by exact, asserted
replacements (text processing only; starts no process; writes two NEW files, opened with 'x', only after every
replacement of both has applied).

Usage: python3 -I make_v4_template.py
Inputs:  A/final/main_text_v3_template.md, A/final/claims_extract_v3.py (unchanged)
Outputs: A/final/main_text_v4_template.md, A/final/claims_extract_v4.py
Each replacement must apply exactly once. The changes are a. to f. of the Phase 6c brief, section 2;
diff_v3_to_v4.txt records every change of the generated text.
"""
import os

A = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'

STATEMENT = (
    "The report's first version was changed on the session's fifteen findings. The second held three errors, found by "
    "the subagent in Phase 6 after the session's reading found none; the material one, a section-6 sentence, could be "
    "read as saying that the theorem proves that no such cell or pair exists. The subagent's re-reading in Phase 6b "
    "corrected six further inaccuracies. The third did not yet list the Phase 6b message with three Read calls. The "
    "evidence folder's `subagent/report/` holds the three earlier versions and the differences between consecutive "
    "versions.")

T_REPL = [
    ('e. preamble: four addenda',
     'as corrected and continued by its three addenda, `process/briefs/phase5/session_figures_addendum_1.txt`, '
     '`process/briefs/phase6/session_figures_addendum_2.txt` and `process/briefs/phase6b/session_figures_addendum_3.txt` '
     '(an "item" below is one of theirs)',
     'as corrected and continued by its four addenda, `process/briefs/phase5/session_figures_addendum_1.txt`, '
     '`process/briefs/phase6/session_figures_addendum_2.txt`, `process/briefs/phase6b/session_figures_addendum_3.txt` '
     'and `process/briefs/phase6c/session_figures_addendum_4.txt` (an "item" below is one of theirs)'),
    ('d. section 8: nine state checks up to this version',
     "The session's eight state checks (2026-12-09 16:27:39 GMT, 2026-12-09 17:15:45 GMT, 2026-12-09 17:36:21 GMT, "
     "2026-12-09 17:54:29 GMT, 2026-12-09 18:14:54 GMT, 2026-12-09 19:12:05 GMT, 2026-12-09 19:49:25 GMT and "
     "2026-12-09 20:36:21 GMT; items G, G', G'' and G''') found the three lists unchanged and nothing staged, with 18, "
     "19, 19, 20, 20, 20, 20 and 20 status entries;",
     "The session's nine state checks up to this version (2026-12-09 16:27:39 GMT, 2026-12-09 17:15:45 GMT, "
     "2026-12-09 17:36:21 GMT, 2026-12-09 17:54:29 GMT, 2026-12-09 18:14:54 GMT, 2026-12-09 19:12:05 GMT, 2026-12-09 "
     "19:49:25 GMT, 2026-12-09 20:36:21 GMT and 2026-12-09 21:00:19 GMT; items G, G', G'', G''' and G4) found the three "
     "lists unchanged and nothing staged, with 18, 19, 19, 20, 20, 20, 20, 20 and 20 status entries;"),
    ('c. section 9(a): the audits of Phases 1 to 6b',
     "by the session's audits of Phases 1 to 6 (items H', H'' and H''') no command of the subagent named a protected "
     "location or mutated git.",
     "by the session's audits of Phases 1 to 6b (items H', H'', H''' and H4) no command of the subagent named a "
     "protected location or mutated git."),
    ('a. 9(d) header',
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6b up to this version,",
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6c up to this version,"),
    ('a. 9(d) rows logged after the third version',
     "| 6b | logged 20:43:32 | failure: the step-0 command (20:43:22) called a display program by a path that does not "
     "exist; the digest file had been written and was shown by the next command |",
     "| 6b | logged 20:43:32 | failure: the step-0 command (20:43:22) called a display program by a path that does not "
     "exist; the digest file had been written and was shown by the next command |\n"
     "| 6b | logged 20:56:51 (steps log) | correction: the left-out list of the second staging tree had omitted one "
     "scratch file, the digests of the Phase 4 state check, neither placed nor listed; listed in the third tree's |\n"
     "| 6b | logged 20:58:25 (stamp 20:44:00) | breach of the one-call rule: one message held three Read calls on the "
     "report's second version; noticed after the third version was generated |"),
    ('b. counts: messages with more than one tool call',
     "Messages with more than one tool call: 4 by the subagent's logs (one in Phase 1, three in Phase 4, none in Phases "
     "5, 6 and 6b up to this version) and 4 by the session's audits of Phases 1 to 6 (items H', H'' and H'''; none in "
     "Phases 5 and 6).",
     "Messages with more than one tool call: 5 by the subagent's logs (one in Phase 1, three in Phase 4, one in Phase "
     "6b, none in Phases 5, 6 and 6c up to this version) and 5 by the session's audits of Phases 1 to 6b (items H', "
     "H'', H''' and H4: one in Phase 1, three in Phase 4, one in Phase 6b)."),
    ('b. counts: relative paths by the subagent, continued to Phase 6c',
     "none in Phases 1 to 2, 4, 5 and 6b up to this version; in Phase 3",
     "none in Phases 1 to 2, 4, 5, 6b and 6c up to this version; in Phase 3"),
    ('b. counts: relative paths by the session in Phase 6b',
     "which the audit's pattern does not match); its test matches no object name",
     "which the audit's pattern does not match), none in Phase 6b (item H4); its test matches no object name"),
    ('b. and f. the failures list (J4) and the statement on the report\'s versions',
     "held 43 items in its version of Phase 6b (item J''').",
     "held 44 items in its version of Phase 6c (item J4).\n\n" + STATEMENT),
]

C_REPL = [
    ('docstring', '"""Phase 4, third version for Phase 6b: list every number',
     '"""Phase 4, fourth version for Phase 6c: list every number'),
    ('snapshot values of the fourth version',
     "    A + '/final/snapshot_values_v3.txt', A + '/record_parity_run.txt',\n",
     "    A + '/final/snapshot_values_v4.txt', A + '/record_parity_run.txt',\n"),
    ('addendum 4, the failures list of Phase 6c and the decisions files',
     "    SP + '/fcv_inputs_phase6b/my_failures.txt',\n",
     "    SP + '/fcv_inputs_phase6b/my_failures.txt', SP + '/fcv_inputs_phase6c/session_figures_addendum_4.txt',\n"
     "    SP + '/fcv_inputs_phase6c/my_failures.txt', SP + '/fcv_inputs_phase6b/session_decisions_on_reading_2.txt',\n"
     "    SP + '/fcv_inputs_phase6c/session_decisions_3.txt',\n"),
]


def apply(src, repl):
    with open(src, encoding='utf-8') as f:
        text = f.read()
    for label, old, new in repl:
        n = text.count(old)
        assert n == 1, '%s: %d occurrences in %s' % (label, n, src)
        text = text.replace(old, new)
        print('applied: %s (%+d characters)' % (label, len(new) - len(old)))
    return text


for p in (SP + '/fcv_inputs_phase6c/session_figures_addendum_4.txt', SP + '/fcv_inputs_phase6c/my_failures.txt',
          SP + '/fcv_inputs_phase6b/session_decisions_on_reading_2.txt', SP + '/fcv_inputs_phase6c/session_decisions_3.txt'):
    assert os.path.isfile(p), 'missing source: ' + p
assert len(STATEMENT.split()) <= 90, 'statement f: %d words' % len(STATEMENT.split())
print('statement f: %d words' % len(STATEMENT.split()))
t_text = apply(A + '/final/main_text_v3_template.md', T_REPL)
c_text = apply(A + '/final/claims_extract_v3.py', C_REPL)
for path, text in ((A + '/final/main_text_v4_template.md', t_text), (A + '/final/claims_extract_v4.py', c_text)):
    with open(path, 'x', encoding='utf-8') as f:
        f.write(text)
    print('written %s: %d characters, %d lines' % (path, len(text), text.count('\n')))
