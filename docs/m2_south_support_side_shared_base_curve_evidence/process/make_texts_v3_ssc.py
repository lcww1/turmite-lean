#!/usr/bin/env python3
"""Orchestrator (ssc): the third versions of the evidence README and of the commit message, from the second versions
by replacements that must each match exactly once. Each replacement carries the label of the finding of the
subagent's Phase 6 reading that it answers (R- = README, M- = commit message) or of the session's own change (T).
Writes evidence_README_v3.md and commit_message_v3.txt in review_ssc/ (neither may exist) and prints, for each
replacement, its label and the first line number of the second version that it changes.
usage: python3 -I make_texts_v3_ssc.py"""
import hashlib, os, sys

R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'

README = [
 ('T1', "session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4 and 5 (02:21:40 and 03:00:46):\n"
        "unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result).\n"
        "The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes, sha256\n"
        "`fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`) is not committed, and its hash is in\n",
        "session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4, 5 and 6 (02:21:40, 03:00:46 and\n"
        "03:51:49): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first\n"
        "result). The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes,\n"
        "sha256 `fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`) is not committed, and its hash is in\n"),
 ('R-5', "  re-checked no proof of an inherited theorem: it read the statements that its checks needed and, to check one\n",
        "  re-checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which\n"
        "  the 39 roots depend, item 8): it read the statements that its checks needed and, to check one\n"),
 ('T2+R-4', "  staging tree and its check of the names in the session's texts; `phase6/`: the like files of its Phase 6), and\n"
        "  under `report/` how the report was built (the generator and the template of the placed version, the claims\n"
        "  script and its lists, the quotation, citation and word-count checks with their outputs, the differences between\n"
        "  the versions and the texts of the earlier versions). Its readings of the session's texts are not files of their\n"
        "  own: they are in its hand-backs under `process/`.\n",
        "  staging tree and its check of the names in the session's texts; `phase6/`: preflight and state check, the script\n"
        "  that made its third staging tree and its check of names with its output), and under `report/` how the report was\n"
        "  built (the generator with its output and the template of the placed version, the claims script and its list, the\n"
        "  quotation, citation and word-count checks with their outputs, the comparison that shows sections 3 to 7\n"
        "  unchanged since the second version, the differences between the versions and the texts of the earlier versions).\n"
        "  Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.\n"),
 ('T3', "- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5\n"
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
        "  rule; section 9 of the report gives both counts as they stood when it was written.\n",
        "- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6\n"
        "  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): seven\n"
        "  messages with more than one tool call (one in Phase 2 with two Edit calls on a scratch script; four in Phase 4,\n"
        "  two with two Read calls each on the session's input files and two with two Edit calls each on its scratch\n"
        "  template; one in Phase 5 and one in Phase 6, each with an Edit of a scratch script and a Bash call); one\n"
        "  error-flagged tool result, in Phase 6 (03:27:32: a display command ended with exit code 127; by the subagent's\n"
        "  hand-back it had named `cat` at a path where it is not), and no call that the harness refused; eleven\n"
        "  commands that name a repository path in relative form (the five run commands of items 1 to 5, in Phase 3, where\n"
        "  the brief allowed the scripts' documented form; four that only append log text, two in Phase 1, one in Phase 3\n"
        "  and one in Phase 6; one state check of Phase 1 whose filter names the module directory; and one command of Phase\n"
        "  6 that used the path of this folder's `subagent/` as a match string over its own staging map); one\n"
        "  `python3 --version` without `-I` in Phase 2, which the Phase 2 brief prescribed in that form and which runs no\n"
        "  script; no command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no\n"
        "  `rm`; two compactions of its context, in Phase 4 and in Phase 6 (the marks in its record are stamped 01:05:12\n"
        "  and 03:22:21). Its three Write or Edit calls outside its scratch folder are on the two module files it was to\n"
        "  write. Its own logs under `subagent/logs/` list its breaches and failed commands, among them some that these\n"
        "  audits do not count. They list the same seven messages with more than one tool call; the two Read pairs of\n"
        "  Phase 4 were entered on the session's finding (its conduct log, 02:32:10). They count the relative forms by\n"
        "  another rule; section 9 of the report gives both counts as they stood when it was written. The placed copies of\n"
        "  its logs end at 03:42:49, before its hand-back of Phase 6; what it logged after that is in its hand-backs.\n"),
 ('R-6+T4', "  its own checks had defects that it found on reading their outputs again (items 22 and 23); and the subagent's\n"
        "  reading of Phase 5 showed four false sentences in the first versions of this README and of the commit message,\n"
        "  corrected before the placement (item 28).\n",
        "  its own checks had defects that it found on reading their outputs again (items 22 and 23); the subagent's\n"
        "  reading of Phase 5 showed four false sentences and fourteen inexact ones in the first versions of this README and\n"
        "  of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen\n"
        "  findings on the second versions and on the texts beside them, one of them material: the session's listing of\n"
        "  what it places left out files that this README cites (item 33). The session's decisions on the findings of both\n"
        "  readings are in `process/session_decisions_on_readings.txt`.\n"),
]

MESSAGE = [
 ('M-1+M-2', "Not re-checked by either party: the proofs of the inherited theorems. Both read the\n"
        "inherited statements they needed and some inherited proof lines; section 9(e) of the\n"
        "report says which. Not checked by the session: the independent review that the\n"
        "commission cites, which it has not seen; and the paper argument of\n"
        "docs/m2_lower_row_separation_equality_case_report.md §5, which it did not re-derive.\n"
        "The report's sections on the two proofs are prose; the kernel checks the Lean.\n",
        "Not re-checked by reading, by either party: the proofs of the inherited theorems. Those\n"
        "in the import closure of the new modules are checked mechanically: by Lean's kernel in\n"
        "the session's fresh build of the 184-module snapshot, and again by the nanoda check as\n"
        "far as the new constants depend on them. Both parties read the inherited statements\n"
        "they needed and some inherited proof lines; section 9(e) of the report says which. Seen\n"
        "by neither party: the independent review that the commission cites. Not checked by the\n"
        "session: the paper argument of docs/m2_lower_row_separation_equality_case_report.md §5,\n"
        "which it did not re-derive. The report's sections on the two proofs are prose; the\n"
        "kernel checks the Lean.\n"),
 ('T3', "- the subagent, by the session's script audits of its record up to its Phase 5\n"
        "  hand-back: six messages with more than one tool call (its own logs list the same six,\n"
        "  two of them entered on the session's finding);\n"
        "- the subagent, by the same audits: nine commands naming a repository path in relative\n"
        "  form: the five run commands in the scripts' documented form, which the brief allowed,\n"
        "  three that only append log text, and one state check whose filter names the module\n"
        "  directory;\n",
        "- the subagent, by the session's script audits of its record up to its Phase 6\n"
        "  hand-back: seven messages with more than one tool call (its own logs list the same\n"
        "  seven, two of them entered on the session's finding);\n"
        "- the subagent, by the same audits: eleven commands naming a repository path in\n"
        "  relative form: the five run commands in the scripts' documented form, which the brief\n"
        "  allowed, four that only append log text, one state check whose filter names the\n"
        "  module directory, and one command that used such a path as a match string over its\n"
        "  own staging map;\n"),
 ('M-3+T4', "- the session: the subagent's reading showed four false sentences in the first versions\n"
        "  of the evidence README and of this message, corrected before the placement\n"
        "  (my_failures.txt, item 28).\n",
        "- the session: the subagent's reading of Phase 5 showed four false sentences and\n"
        "  fourteen inexact ones in the first versions of the evidence README and of this\n"
        "  message, all corrected before the placement (my_failures.txt, item 28);\n"
        "- the session: the subagent's reading of Phase 6 had fifteen findings on the second\n"
        "  versions and on the texts beside them, one of them material: the session's listing of\n"
        "  what it places left out files that the README cites (my_failures.txt, item 33).\n"),
]


def apply(src, dst, reps, limit, exempt):
    s = open(R + src, encoding='utf-8').read()
    first = s
    assert not os.path.exists(R + dst), dst + ' exists already'
    for label, a, b in reps:
        assert s.count(a) == 1 and first.count(a) == 1, (label, s.count(a), first.count(a), a[:60])
        line = first[:first.index(a)].count('\n') + 1
        s = s.replace(a, b)
        print('   %-10s first changed line of the second version: %d | lines %d -> %d' % (label, line, a.count('\n'), b.count('\n')))
    long_ = [(i + 1, len(l)) for i, l in enumerate(s.split('\n')) if len(l) > limit and not exempt(l)]
    print('%s: %d lines, %d bytes, sha256 %s | lines over %d (table rows and trailer lines apart): %s'
          % (dst, s.count('\n'), len(s.encode()), hashlib.sha256(s.encode()).hexdigest(), limit, long_))
    return s, long_


# both texts are computed first; nothing is written unless neither has a line over its limit
t1, l1 = apply('evidence_README_v2.md', 'evidence_README_v3.md', README, 118, lambda l: l.startswith('|'))
t2, l2 = apply('commit_message_v2.txt', 'commit_message_v3.txt', MESSAGE, 89, lambda l: l.startswith('Attribution:'))
if l1 or l2:
    print('NOTHING WRITTEN: a line is over its limit')
    sys.exit(1)
open(R + 'evidence_README_v3.md', 'w', encoding='utf-8').write(t1)
open(R + 'commit_message_v3.txt', 'w', encoding='utf-8').write(t2)
print('written: evidence_README_v3.md, commit_message_v3.txt')
