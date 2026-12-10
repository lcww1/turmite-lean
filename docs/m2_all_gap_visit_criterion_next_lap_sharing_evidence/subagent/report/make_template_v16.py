"""make_template_v16.py (subagent scratch, Phase 6, Task A). Text processing only: reads template v14 (the template of
main_text_v2.md), applies asserted replacements (each old text must occur exactly the stated number of times) and
writes template v16 with exclusive creation. Starts no process. Usage: python3 -I make_template_v16.py

Template v16 replaces template v15 (made by make_template_v15.py at 2026-12-10 02:17:53 GMT, which produced
main_text_v3.md). It holds the replacements of v15 for the session's findings V1 to V8, with three of them changed,
and three corrections of errors that the subagent found itself after main_text_v3.md was generated:
- V5: the clause on 01:54:21 is dropped (the subagent's logs record no check output for that time);
- V2/V3: the sentence under the failures table speaks of Phase 5 only, and rows for Phase 6 are added (E3);
- V8: run 7's compilations are of the new modules, so the inherited ones are named as those of runs 2 to 6;
- E1: section 9(e), the subagent's reading of inherited files (its steps log, lines 19 to 43, and its Phase 4 display
  of the private lemma's proof), which the first two versions understated;
- E2: section 9(f), 'it' made 'the session' where the session's figures speak of the session;
- E3: the Phase 6 rows of the failures table in section 9(d)."""
import sys

F = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/final/'
SRC = F + 'main_text_template_v14.md'
DST = F + 'main_text_template_v16.md'

PHASE4_LAST_ROW = ("| 4 | logged 2026-12-10 01:10:20 | breach of the one-call rule: one message held two Edit calls on the "
                   "subagent's own claims-check script |")
PHASE6_ROWS = (
    "\n| 6 | 2026-12-10 02:19:38; logged 02:28:32 | a trial count by `count_words.py` printed `RESULT: FAIL`: that script "
    "tests the Phase 5 limit of 5,400 words (the draft had 5,422); the Phase 6 limit, 5,500, is tested by "
    "`count_words_2.py`; not a failed command |"
    "\n| 6 | after 2026-12-10 02:21:41; logged 02:28:32 | the subagent's context was compacted, the second time; logged "
    "at once; the rules and the Phase 6 brief re-read between 02:28:32 and 02:30:16 |"
    "\n| 6 | logged 2026-12-10 02:30:16 | correction of the log: the harness displays shown with the compaction were "
    "logged in part at 02:28:32 and in full at 02:30:16 |"
    "\n| 6 | logged 2026-12-10 02:28:32 and 02:38:44 | possible breaches of the path rule, found on review: scratch paths "
    "printed shortened in the output of three displays (2026-12-10 02:21:41, 02:33:52, 02:37:13); two inherited files "
    "named by bare name as search patterns in a header (02:30:16) |"
    "\n| 6 | logged 2026-12-10 02:39:44 and 02:40:58 | errors of this text found by the subagent: the first two versions, "
    "and this version as first generated (2026-12-10 02:20:05), understated its reading of inherited files (see (e)); "
    "that first generation also named a state check at 01:54:21 that its logs do not record |"
)

PAIRS = [
    ('V4a', 1, "; second version, 2026-12-10, by the subagent", "; third version, 2026-12-10, by the subagent"),
    ('V4b', 1,
     "items with a prime, such as D1' and G', those of its addendum, "
     "`process/briefs/phase5/session_figures_addendum_1.txt`.",
     "items with a prime, such as D1' and G', those of its first addendum, "
     "`process/briefs/phase5/session_figures_addendum_1.txt`; items with two primes, such as K'' and H'', those of its "
     "second addendum, `process/briefs/phase6/session_figures_addendum_2.txt`."),
    ('V7', 1, "lines 16 and 52 of this milestone's record hold other sentences.",
     "lines 16 and 52 of this milestone's record hold other text."),
    ('V6a', 1,
     "the session's audits list no Read of a closed module in any phase (items H and H').",
     "the session's audits list no Read of a closed module in Phases 1 to 5 (items H, H' and H'')."),
    ('V6b', 1,
     "by the session's audits none named a protected location (item H) |",
     "by the session's audits none named a protected location in Phases 1 to 5 (items H, H' and H'') |"),
    ('V5a', 1,
     "and on 2026-12-10 at 01:18:02 GMT found the three lists unchanged and nothing staged, with 18, 19, 20, 20 and 20 "
     "status entries (items G and G').",
     "and on 2026-12-10 at 01:18:02 and 01:55:25 GMT found the three lists unchanged and nothing staged, with 18, 19, "
     "20, 20, 20 and 20 status entries (items G, G' and G'')."),
    ('V5b', 1,
     "its state checks of 2026-12-10 01:15:27 GMT and 01:33:06 GMT found the 20 status entries unchanged, nothing "
     "staged and `git diff --stat` empty.",
     "its state checks of 2026-12-10 at 01:15:27, 01:33:06, 01:50:54 and 02:15:53 GMT found the 20 status entries "
     "unchanged, nothing staged and `git diff --stat` empty."),
    ('V3a', 1,
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 5 as far as its logs went when this "
     "version was generated,",
     "(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6 as far as its logs went when this "
     "version was generated,"),
    ('E3', 1, PHASE4_LAST_ROW, PHASE4_LAST_ROW + PHASE6_ROWS),
    ('V3b, V2a', 1,
     "The three counts, by party; the session's audits cover Phases 1 to 4 (items H and H'), and its audit of Phase 5 "
     "cannot be in this text:",
     "The subagent's logs of Phase 5 hold no failure and no breach. The three counts, by party; the session's audits "
     "cover Phases 1 to 5 (items H, H' and H''), and its audit of Phase 6 cannot be in this text:"),
    ('V2b', 1,
     "| count | Phase 1 | Phase 2 | Phase 3 | Phase 4 | Phase 5, to this version |\n|---|---|---|---|---|---|\n"
     "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 |\n"
     "| the same, the session's audits (items H and H') | 1 | 0 | 2 | 1 | — |\n"
     "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 |\n"
     "| the same, the session's audits (items H and H') | 0 | 0 | 0 | 0 | — |\n"
     "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 |\n"
     "| the same, the session's audits (items H and H') | 0 | 0 | 13 | 2 | — |",
     "| count | Phase 1 | Phase 2 | Phase 3 | Phase 4 | Phase 5 | Phase 6, to this version |\n"
     "|---|---|---|---|---|---|---|\n"
     "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 | 0 |\n"
     "| the same, the session's audits (items H, H' and H'') | 1 | 0 | 2 | 1 | 0 | — |\n"
     "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 | 0 |\n"
     "| the same, the session's audits (items H, H' and H'') | 0 | 0 | 0 | 0 | 0 | — |\n"
     "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 | 0 |\n"
     "| the same, the session's audits (items H, H' and H'') | 0 | 0 | 13 | 2 | 0 | — |"),
    ('V2c', 1,
     "`process/my_failures.txt`, holds 19 items (items J and J').",
     "`process/my_failures.txt`, holds 23 items (items J, J' and J'')."),
    ('V1', 1,
     "(e) Up to Phase 4 the session read no proof of an inherited theorem (item K); in its review of the first version "
     "it read lines 236 to 256 of `ShortestGap.lean`, the private lemma's proof (item K').",
     "(e) By the session's account of its own record (item K''), it displayed proof text of inherited declarations: on "
     "2026-12-09 at 22:45:10, before the first brief, lines 126 to 260 of the accepted `ShortestGap.lean`, the six "
     "private helpers and the private lemma with their proofs; parts of them again at 22:54:56, 23:23:12 and 23:32:28 "
     "and on 2026-12-10 at 01:22:41; and lines of `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` and "
     "`TurmiteLean/Parity/Companions.lean` that hold proof lines. It verified no inherited proof by reading. Its "
     "figures said until their second addendum that it had read none, and the first two versions of this report took "
     "that over."),
    ('E1', 1,
     "The subagent read, of inherited files, the statements it applies, the declaration lines it cites and the whole "
     "of `ShortestGap.lean`, whose private helpers it copied; it checked no inherited proof by reading.",
     "By its step log (`subagent/logs/steps_log.txt`, lines 19 to 43), the subagent read in Phase 1, of inherited Lean "
     "files, `ShortestGap.lean` (whose private helpers it copied) and `TilingConnectivity.lean` whole and line ranges "
     "of twelve others, some of which hold proof lines (by the line numbers of item K'', its ranges of "
     "`FirstContact.lean` and `Companions.lean`); in Phases 4 and 6 it displayed parts of `ShortestGap.lean` again, in "
     "Phase 4 the private lemma's proof. It verified no inherited proof by reading. The first two versions of this "
     "report named only statements, declaration lines and `ShortestGap.lean`."),
    ('V8', 1,
     "(258 `Compiled` lines in run 1, item F1, and the focused drivers' own).",
     "(258 `Compiled` lines in run 1, item F1, and those of runs 2 to 6; run 6 compiled the two modules of the "
     "accepted directory `PlateauFirstContactVisitCount/`, output lines 241 and 257, which lie outside that closure)."),
    ('E2', 1, "By the session's figures it ran no", "By its own figures the session ran no"),
]


def main():
    with open(SRC, encoding='utf-8') as handle:
        text = handle.read()
    for label, times, old, new in PAIRS:
        n = text.count(old)
        if n != times:
            sys.exit(f'{label}: old text occurs {n} times, expected {times}')
        text = text.replace(old, new)
        print(f'{label}: applied {times} time(s) (old {len(old.split())} words, new {len(new.split())} words)')
    with open(DST, 'x', encoding='utf-8') as handle:
        handle.write(text)
    print(f'written {DST}')


main()
