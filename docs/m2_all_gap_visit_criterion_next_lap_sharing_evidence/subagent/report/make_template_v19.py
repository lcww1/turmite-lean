"""make_template_v19.py (subagent scratch, Phase 7, Task A). Text processing only: reads template v16 (the template of
main_text_v3_2.md, the third version), applies asserted replacements (each old text must occur exactly the stated
number of times) and writes template v19 with exclusive creation. Starts no process.
Usage: python3 -I make_template_v19.py

Template v19 replaces template v18, which produced main_text_v4.md (2026-12-10 03:14:59 GMT). After that generation the
subagent's review of its own logs found further possible breaches of the path rule in Phases 1, 2 and 4 to 7 (logged
in failures.txt at 2026-12-10 03:22:02): labels of commands and log entries that name a file by bare name, and the
closing lines of the log copies of the first three staging trees, which give destinations in the maps'
repository-relative form. The sentence under the failures table of 9(d) said that the logs of Phase 5 hold no failure
and no breach; it no longer holds, so it goes, and each phase gets its row. Everything else is v18's: the session's
findings W1 to W7 on the third version and the adaptations A1 to A3 (none an error of the third version):
- A1: the last Phase 6 row of 9(d) said "this version as first generated"; in the fourth version that row speaks of
  the third version, so it names it;
- A2: 9(e) bounds the subagent's later displays of ShortestGap.lean by "up to this version";
- A3: the Phase 6 compaction row gains the session's record stamp, which its audit of Phase 6 (item H''') now gives,
  as the head of 9(d) promises ("with the session's record stamps where its audits give them")."""
import sys

F = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/final/'
SRC = F + 'main_text_template_v16.md'
DST = F + 'main_text_template_v19.md'

OLD_TABLE = (
    "| count | Phase 1 | Phase 2 | Phase 3 | Phase 4 | Phase 5 | Phase 6, to this version |\n"
    "|---|---|---|---|---|---|---|\n"
    "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H' and H'') | 1 | 0 | 2 | 1 | 0 | — |\n"
    "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H' and H'') | 0 | 0 | 0 | 0 | 0 | — |\n"
    "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H' and H'') | 0 | 0 | 13 | 2 | 0 | — |")
NEW_TABLE = (
    "| count | Phase 1 | Phase 2 | Phase 3 | Phase 4 | Phase 5 | Phase 6 | Phase 7, to this version |\n"
    "|---|---|---|---|---|---|---|---|\n"
    "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H', H'' and H''') | 1 | 0 | 2 | 1 | 0 | 0 | — |\n"
    "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H', H'' and H''') | 0 | 0 | 0 | 0 | 0 | 0 | — |\n"
    "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 | 0 | 0 |\n"
    "| the same, the session's audits (items H, H', H'' and H''') | 0 | 0 | 13 | 2 | 0 | 0 | — |")
REVIEW = "| logged 2026-12-10 03:22:02 | possible breach"
LAST_PHASE1 = ("| 1 | logged 2026-12-09 23:21:05 | breach of the reading list: the step-0 command of 22:56:25 displayed "
               "`lean-toolchain` |")
ROW1 = (f"\n| 1 {REVIEW} of the path rule, found on review in Phase 7: one clock label (2026-12-09 23:20:07) named a "
        "scratch file by bare name |")
LAST_PHASE2 = "| 2 | logged 2026-12-09 23:43:34 | correction of the log: Phase 2 had one background notification, not three |"
ROW2 = (f"\n| 2 {REVIEW} of the path rule, found on review in Phase 7: one clock label (2026-12-09 23:35:04) named a "
        "repository file by bare name |")
LAST_PHASE4 = ("| 4 | logged 2026-12-10 01:10:20 | breach of the one-call rule: one message held two Edit calls on the "
               "subagent's own claims-check script |")
ROW4 = (f"\n| 4 {REVIEW}es of the path rule, found on review in Phase 7: three clock labels (01:02:47, 01:11:37, "
        "01:14:35) named scratch files by bare name; the closing lines of the log copies of the first staging tree give "
        "the copies' destinations in the map's repository-relative form |")
ROW5 = (f"\n| 5 {REVIEW}es of the path rule, found on review in Phase 7: two clock labels (01:44:12, 01:52:58) and two "
        "step-log entries named files by bare name; the closing lines of the second staging tree's log copies, as in "
        "Phase 4 |")
LAST_PHASE6_END = "that first generation also named a state check at 01:54:21 that its logs do not record |"
ROW6 = (f"\n| 6 {REVIEW}es of the path rule, found on review in Phase 7: four clock labels (02:20:05, 02:43:34, "
        "02:43:37, 02:45:40) named scratch files by bare name; the log entry of 02:39:44 named the accepted module by "
        "bare name; the closing lines of the third staging tree's log copies, as in Phase 4 |")
ROW7A = ("\n| 7 | logged 2026-12-10 03:12:58 | possible breach of the path rule, found on review: the labels of two "
         "displays (03:07:23, 03:09:46) named parts of destination names of the session's listing as search patterns |")
ROW7B = (f"\n| 7 {REVIEW}es of the path rule, found on review: two clock labels (03:14:59, 03:15:03) named scratch "
         "files by bare name |")

PAIRS = [
    ('W4a', 1, "; third version, 2026-12-10, by the subagent", "; fourth version, 2026-12-10, by the subagent"),
    ('W4b', 1,
     "those of its second addendum, `process/briefs/phase6/session_figures_addendum_2.txt`.",
     "those of its second addendum, `process/briefs/phase6/session_figures_addendum_2.txt`; items with three primes, "
     "such as H''' and K''', those of its third addendum, `process/briefs/phase7/session_figures_addendum_3.txt`."),
    ('W6a', 1,
     "the session's audits list no Read of a closed module in Phases 1 to 5 (items H, H' and H'').",
     "the session's audits list no Read of a closed module in Phases 1 to 6 (items H, H', H'' and H''')."),
    ('W6b', 1,
     "by the session's audits none named a protected location in Phases 1 to 5 (items H, H' and H'') |",
     "by the session's audits none named a protected location in Phases 1 to 6 (items H, H', H'' and H''') |"),
    ('W5a', 1,
     "The session's state checks on 2026-12-09 at 22:49:14, 23:22:36, 23:45:55 and 23:59:16 GMT and on 2026-12-10 at "
     "01:18:02 and 01:55:25 GMT found the three lists unchanged and nothing staged, with 18, 19, 20, 20, 20 and 20 "
     "status entries (items G, G' and G'').",
     "Up to the generation of this version the session's state checks on 2026-12-09 at 22:49:14, 23:22:36, 23:45:55 "
     "and 23:59:16 GMT and on 2026-12-10 at 01:18:02, 01:55:25 and 02:53:03 GMT found the three lists unchanged and "
     "nothing staged, with 18, 19, 20, 20, 20, 20 and 20 status entries (items G, G', G'' and G'''); its later checks "
     "are placed in `orchestrator_checks/`."),
    ('W5b', 1,
     "; its state checks of 2026-12-10 at 01:15:27, 01:33:06, 01:50:54 and 02:15:53 GMT found the 20 status entries "
     "unchanged, nothing staged and `git diff --stat` empty.",
     "; up to the generation of this version its state checks of 2026-12-10 at 01:15:27, 01:33:06, 01:50:54, "
     "02:15:53, 02:46:06 and 03:06:31 GMT found the 20 status entries unchanged, nothing staged and `git diff --stat` "
     "empty, and its logs hold the later ones."),
    ('W3', 1, "Phases 1 to 6 as far as its logs went when this version was generated,",
     "Phases 1 to 7 as far as its logs went when this version was generated,"),
    ('row 1', 1, LAST_PHASE1, LAST_PHASE1 + ROW1),
    ('row 2', 1, LAST_PHASE2, LAST_PHASE2 + ROW2),
    ('rows 4 and 5', 1, LAST_PHASE4, LAST_PHASE4 + ROW4 + ROW5),
    ('A3', 1, "| the subagent's context was compacted, the second time; logged at once;",
     "| the subagent's context was compacted, the second time (the session's record stamp 2026-12-10 02:21:41, item "
     "H'''); logged at once;"),
    ('A1', 1,
     "errors of this text found by the subagent: the first two versions, and this version as first generated "
     "(2026-12-10 02:20:05),",
     "errors of the report found by the subagent: its first two versions, and the third version as first generated "
     "(2026-12-10 02:20:05),"),
    ('rows 6 and 7', 1, LAST_PHASE6_END, LAST_PHASE6_END + ROW6 + ROW7A + ROW7B),
    ('W2a', 1,
     "The subagent's logs of Phase 5 hold no failure and no breach. The three counts, by party; the session's audits "
     "cover Phases 1 to 5 (items H, H' and H''), and its audit of Phase 6 cannot be in this text:",
     "The three counts, by party; the session's audits cover Phases 1 to 6 (items H, H', H'' and H'''); its audits of "
     "Phase 7 and of the later phases are not in this text, and all of them are placed as "
     "`process/orchestrator_transcript_audits.txt`:"),
    ('W2b', 1, OLD_TABLE, NEW_TABLE),
    ('W1', 1,
     "The session's own list of its failures and faults, `process/my_failures.txt`, holds 23 items (items J, J' and "
     "J'').",
     "The session's own list of its failures and faults is `process/my_failures.txt`; it held 25 items when this "
     "version was generated (items J, J', J'' and J''')."),
    ('A2', 1,
     "in Phases 4 and 6 it displayed parts of `ShortestGap.lean` again, in Phase 4 the private lemma's proof.",
     "up to this version it displayed parts of `ShortestGap.lean` again in Phases 4 and 6, in Phase 4 the private "
     "lemma's proof."),
    ('W7', 1,
     "and those of runs 2 to 6; run 6 compiled the two modules of the accepted directory "
     "`PlateauFirstContactVisitCount/`, output lines 241 and 257, which lie outside that closure).",
     "and those of runs 2 to 6: in runs 2 to 5 six inherited modules, three inside that closure and three outside it "
     "(item N'''), and in run 6 the two modules of the accepted directory `PlateauFirstContactVisitCount/`, output "
     "lines 241 and 257, which lie outside it)."),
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
