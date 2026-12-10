#!/usr/bin/env python3
"""Orchestrator (agv): make the FOURTH versions of two texts of the session from their third versions (the ones that
the subagent read in its Phase 7), after the subagent's third reading (5 findings, none material, all taken):
  evidence_README_DRAFT_v3.md  -> evidence_README_DRAFT_v4.md   (the keyed draft; fill_readme_agv.py fills it)
  commit_message_v3.txt        -> commit_message_v4.txt
The nanoda README's third version had no finding and is not changed. The README is changed by one replacement of an
exact passage (it must occur exactly once). The commit message is changed by replacing line ranges of its third
version, each range asserted by the first words of its first line and the last words of its last line; the new
paragraphs are wrapped by this script at 88 characters, as in the third version. Nothing else is changed. Refuses to
overwrite. Text only.
usage: python3 -I patch_texts_v4_agv.py"""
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
 # finding 1: the subagent's Phase 6 displays of the accepted module are staged files too
 ("  which hold proof lines; in its Phase 4 it displayed lines 236 to 256 of the accepted module, the private lemma's\n"
  "  proof, again (`subagent/phase4/p4_source_displays_3.txt`). The report's first two versions and the session's\n"
  "  texts before their third versions named less of this reading (`process/my_failures.txt`, item 24). The session\n"
  "  displayed lines 126 to 260 of the accepted module (the six helpers and the private lemma, statements and proofs)\n"
  "  at 22:45:10, before the first brief, parts of them again at 22:54:56, 23:23:12, 23:32:28 and 2026-12-10 01:22:41,\n"
  "  and, with statements it looked up, lines 250 to 285 of\n",
  "  which hold proof lines; in its Phases 4 and 6 it displayed parts of the accepted module again, in Phase 4 lines\n"
  "  236 to 256, the private lemma's proof (`subagent/phase4/p4_source_displays_3.txt`,\n"
  "  `subagent/phase6/p6_displays_1.txt` and `subagent/phase6/p6_displays_3.txt`). The report's first two versions and\n"
  "  the session's texts before their fourth versions named less of this reading (`process/my_failures.txt`, items 24\n"
  "  and 26). The session displayed lines 126 to 260 of the accepted module (the six helpers and the private lemma,\n"
  "  statements and proofs) at 22:45:10, before the first brief, parts of them again at 22:54:56, 23:23:12, 23:32:28\n"
  "  and 2026-12-10 01:22:41, and, with statements it looked up, lines 250 to 285 of\n"),
]
patch(R + 'evidence_README_DRAFT_v3.md', R + 'evidence_README_DRAFT_v4.md', readme)

# ---------------------------------------------------------------- the commit message (by line ranges)
src = R + 'commit_message_v3.txt'
dst = R + 'commit_message_v4.txt'
assert not os.path.exists(dst), 'exists already: ' + dst
L = open(src, encoding='utf-8').read().split('\n')

SECTION6 = wrap(  # finding 4
 "Section 6 of the new report supersedes the wording of two passages of the earlier report "
 "docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md (lines 752 to 755 and 915 to 916 as the "
 "commission names them; the superseded sentence of the second passage begins with the last word of line 914) "
 "with the commission's two replacement texts. This is a reporting correction: the earlier report, its manifest "
 "and its control files are unchanged, and so is the inherited verifier.")

INHERITED = wrap(  # finding 2
 "Inherited proofs: neither party verified one by reading. Both read some. The subagent, by its step log, read in "
 "its first phase the accepted ShortestGap.lean, from which it copied the six helpers, and TilingConnectivity.lean "
 "whole, and line ranges of twelve other inherited Lean files, some of which hold proof lines; in its Phases 4 and "
 "6 it displayed parts of ShortestGap.lean again, in Phase 4 the private lemma's proof. The session displayed "
 "lines 126 to 260 of ShortestGap.lean (the six helpers and the private lemma, with their proofs) before the first "
 "brief and parts of them later, and, with statements it looked up, lines of two other inherited files that hold "
 "proof lines too (its figures said until their second addendum that it had read none). Mechanically, the "
 "inherited proofs in the import closure of the new modules are checked by Lean's kernel in the session's fresh "
 "build of the 185-module snapshot, and again by the nanoda check as far as the new constants depend on them; the "
 "scripts' own lake env lean calls in the runs of record compiled inherited files anew as well (258 Compiled lines "
 "in run 1; six inherited modules in runs 2 to 5, three of them inside that closure and three outside it; in run 6 "
 "the two modules of the accepted PlateauFirstContactVisitCount directory, which lie outside it). Seen by neither "
 "party: the independent review that the commission cites. Not re-derived on paper by either party (the subagent "
 "by its report): the deductions of the paper audit docs/m2_larger_gap_first_contact_shared_curve_audit.md. The "
 "report's sections on the proofs are prose; the kernel checks the Lean.")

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
 "items 23, 24 and 26);",
 "the session: its correction of a label in its report check broke the script; the first run of that check on the "
 "report's fourth version ended with a syntax error, and the corrected script was rerun (exit 0);",
 "the subagent: the report's first two versions named, of its reading of inherited files, only statements, "
 "declaration lines and ShortestGap.lean, while its step log shows the reading named above; the session's drafts "
 "took that over; the subagent found it in its Phase 6, and the third version as generated again and the fourth "
 "version correct it;",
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
 "the subagent, Phase 7: the report's fourth version was generated twice, the second time after the subagent's "
 "review of its own logs had added possible breaches of the path rule to them; the first line of its hand-back "
 "named the third staging tree, and its next lines corrected that to the fourth; the session's audit of that phase "
 "lists no message with more than one tool call, no second cd and no repository path in relative form;",
 "the subagent's logs list further possible breaches of the path rule: bare file names in log text and in labels "
 "of commands, scratch paths printed in shortened form by displays, and repository-relative destinations in the "
 "closing lines of the log copies of its first three staging trees."))

ranges = [  # (first line, last line, first words of the first line, last words of the last line, new text)
 (41, 46, 'Section 6 of the new report supersedes', 'is the inherited verifier.', SECTION6),
 (112, 130, 'Inherited proofs: neither party verified one by reading.', 'proofs are prose; the kernel checks the Lean.', INHERITED),
 (156, 203, '- the session: the first run of its conformance file failed', '  displays.', ITEMS),
]
for a, b, first, last, new in sorted(ranges, reverse=True):
    assert L[a - 1].startswith(first), (a, L[a - 1][:60])
    assert L[b - 1].endswith(last), (b, L[b - 1][-60:])
    L[a - 1:b] = new.split('\n')
t = '\n'.join(L)
open(dst, 'w', encoding='utf-8').write(t)
wide = [i + 1 for i, x in enumerate(t.split('\n')) if len(x) > 90]
print('commit_message_v4.txt: %d ranges replaced, %d lines, %d bytes | lines over 90 characters: %r' % (
    len(ranges), t.count('\n'), len(t.encode()), wide))
