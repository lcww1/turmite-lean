"""check_claims_7.py (subagent scratch, Phase 7, step 3): the claims list of the report's fourth version as generated
again from template v19. Text processing only; it starts no process. Usage: python3 -I check_claims_7.py TEXT OUTPUT

It is check_claims_6.py (written for template v18) with the entries that template v19 changed: the sentence under the
failures table of 9(d) on Phase 5 is gone, the Phase 7 counts entry of the conduct log is the one written before the
second generation, and the rows of the possible breaches found on review in Phase 7 are new. It takes the entries of
check_claims_2.py (read as a literal by ast.literal_eval, never executed), drops the entries whose fragments the text
no longer holds, renames the fragments that the findings V1 to V8 and W1 to W7 changed (straight from their
second-version form to their fourth-version form), and adds the entries of the passages written since with their
sources. Then it checks exactly as check_claims_2.py does: each fragment must occur in the text (paragraphs joined,
white space collapsed) and each needle in its source (or in the named line of it); OUTPUT (exclusive creation) lists
every entry with the source line, then every number of the text outside code spans, quotations in guillemets and
their tags is tested for coverage; uncovered numbers are listed, and numbers exempt as section or phase references,
heading numbers, table row labels, run labels, names or constants of mathematical expressions are listed with their
reason."""
import ast
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/'
P4 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase4/'
P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase5/'
P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase6/'
P7 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase7/'
R = '/Users/liamwelsh/Claude/turmite-lean/'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/focused_all_gap_sharing/'
SRC = {
    'SF': P4 + 'session_figures.txt', 'ADD': P5 + 'session_figures_addendum_1.txt',
    'ADD2': P6 + 'session_figures_addendum_2.txt', 'ADD3': P7 + 'session_figures_addendum_3.txt',
    'BR4': P4 + 'brief_agv_phase4.md',
    'CLK': A + 'clock.txt', 'STP': A + 'steps_log.txt', 'CND': A + 'conduct.txt', 'FAI': A + 'failures.txt',
    'REC': R + 'docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
    'AUD': R + 'docs/m2_larger_gap_first_contact_shared_curve_audit.md',
    'ER': R + 'docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md',
    'VC': R + 'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean',
    'NL': R + 'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean',
    'D2': A + 'p4_source_displays_2.txt', 'D3': A + 'p4_source_displays_3.txt',
    'T1': A + 'p4_text_facts_1.txt', 'T2': A + 'p4_text_facts_2.txt', 'T4': A + 'p4_text_facts_4.txt',
    'T5': A + 'p4_text_facts_5.txt', 'P5D1': A + 'p5_displays_1.txt', 'P5PRE': A + 'p5_preflight_step0.txt',
    'P5F1': A + 'p5_facts_1.txt', 'P5SC': A + 'p5_state_check_step4.txt', 'P6PRE': A + 'p6_preflight_step0.txt',
    'P6SC': A + 'p6_state_check_step4.txt', 'P7PRE': A + 'p7_preflight_step0.txt',
    'P6D1': A + 'p6_displays_1.txt', 'P6D2': A + 'p6_displays_2.txt', 'FRESH': A + 'p3_freshness.txt',
    'BVC': A + 'build_VisitCriterion.txt', 'BNL': A + 'build_NextLapSharing.txt', 'RAGV': A + 'record_agv_run.txt',
    'IDS': REC + 'plateau_all_gap_sharing_kernel_identities.txt', 'P3F': A + 'p3_frozen.sha256',
    'P4F': A + 'p4_frozen_check_step0.txt', 'LIST': A + 'p4_listing_1.txt', 'RBLD': A + 'record_build_start.txt',
    'CP': R + 'docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/subagent/controls/controls_prep.py',
    'V1T': A + 'final/main_text_v1.md', 'V2T': A + 'final/main_text_v2.md',
}
WINDOWS = {'CP': (270, 345), 'ER': (732, 1127)}   # the only lines of these two files that this script looks at


def entries_of_version_2():
    with open(A + 'final/check_claims_2.py', encoding='utf-8') as handle:
        source = handle.read()
    start = source.index('\nE = [') + len('\nE = ')
    end = source.index('\n]\n', start) + 2
    return ast.literal_eval(source[start:end])


REMOVE = {
    'second version, 2026-12-10',
    "holds 19 items (items J and J')",
    "lines 236 to 256 of `ShortestGap.lean`, the private lemma's proof (item K')",
}
SC = ('its state checks of 2026-12-10 at 01:15:27, 01:33:06, 01:50:54, 02:15:53, 02:46:06 and 03:06:31 GMT found '
      'the 20 status entries unchanged')
ROW1 = "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 | 0 | 0 |"
ROW2 = "| the same, the session's audits (items H, H', H'' and H''') | 1 | 0 | 2 | 1 | 0 | 0 | — |"
ROW3 = "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 | 0 | 0 |"
ROW4 = "| the same, the session's audits (items H, H', H'' and H''') | 0 | 0 | 0 | 0 | 0 | 0 | — |"
ROW5 = "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 | 0 | 0 |"
ROW6 = "| the same, the session's audits (items H, H', H'' and H''') | 0 | 0 | 13 | 2 | 0 | 0 | — |"
RENAME = {
    "lines 16 and 52 of this milestone's record hold other sentences":
        "lines 16 and 52 of this milestone's record hold other text",
    'and on 2026-12-10 at 01:18:02 GMT': 'and on 2026-12-10 at 01:18:02, 01:55:25 and 02:53:03 GMT',
    "with 18, 19, 20, 20 and 20 status entries (items G and G')":
        "with 18, 19, 20, 20, 20, 20 and 20 status entries (items G, G', G'' and G''')",
    'its state checks of 2026-12-10 01:15:27 GMT and 01:33:06 GMT found the 20 status entries unchanged': SC,
    "| messages with more than one tool call, the subagent's review | 1 | 0 | 2 | 1 | 0 |": ROW1,
    "| the same, the session's audits (items H and H') | 1 | 0 | 2 | 1 | — |": ROW2,
    "| commands with a second `cd`, the subagent's review | 0 | 0 | 0 | 0 | 0 |": ROW3,
    "| the same, the session's audits (items H and H') | 0 | 0 | 0 | 0 | — |": ROW4,
    "| commands naming a repository path in relative form, the subagent's review | 0 | 0 | 13 | 2 | 0 |": ROW5,
    "| the same, the session's audits (items H and H') | 0 | 0 | 13 | 2 | — |": ROW6,
}
C6F = ('Phase 6 counts up to the closing of the logs (my own review of my calls of Phase 6): messages with more than '
       'one tool call 0; commands naming a repository path in relative form 0; commands with a second cd 0')
C7 = ('Phase 7 counts up to the regeneration of the fourth version (my own review of my calls of Phase 7): messages '
      'with more than one tool call 0; commands naming a repository path in relative form 0; commands with a second '
      'cd 0; possible breaches of the path rule: those logged at 03:12:58 and 03:22:02 UTC 2026-12-10')
V1A = 'on 2026-12-09 at 22:45:10, before the first brief, lines 126 to 260 of the accepted `ShortestGap.lean`'
V1B = 'parts of them again at 22:54:56, 23:23:12 and 23:32:28 and on 2026-12-10 at 01:22:41'
V8 = 'in run 6 the two modules of the accepted directory `PlateauFirstContactVisitCount/`, output lines 241 and 257'
W7 = "in runs 2 to 5 six inherited modules, three inside that closure and three outside it (item N''')"
E1A = 'By its step log (`subagent/logs/steps_log.txt`, lines 19 to 43), the subagent read in Phase 1'
E1B = '`ShortestGap.lean` (whose private helpers it copied) and `TilingConnectivity.lean` whole and line ranges of twelve others'
E1C = "by the line numbers of item K'', its ranges of `FirstContact.lean` and `Companions.lean`"
E1D = "up to this version it displayed parts of `ShortestGap.lean` again in Phases 4 and 6, in Phase 4 the private lemma's proof"
E1E = 'The first two versions of this report named only statements, declaration lines and `ShortestGap.lean`'
OLD_SENTENCE = ('The subagent read, of inherited files, the statements it applies, the declaration lines it cites and '
                'the whole of `ShortestGap.lean`')
R6A = "| 6 | 2026-12-10 02:19:38; logged 02:28:32 | a trial count by `count_words.py` printed `RESULT: FAIL`"
R6B = ('that script tests the Phase 5 limit of 5,400 words (the draft had 5,422); the Phase 6 limit, 5,500, is tested by '
       '`count_words_2.py`')
R6C = "| 6 | after 2026-12-10 02:21:41; logged 02:28:32 | the subagent's context was compacted, the second time"
R6S = "the session's record stamp 2026-12-10 02:21:41, item H'''"
R6D = 'the rules and the Phase 6 brief re-read between 02:28:32 and 02:30:16'
R6E = '| 6 | logged 2026-12-10 02:30:16 | correction of the log'
R6F = 'logged in part at 02:28:32 and in full at 02:30:16'
R6G = '| 6 | logged 2026-12-10 02:28:32 and 02:38:44 | possible breaches of the path rule'
R6H = '(2026-12-10 02:21:41, 02:33:52, 02:37:13)'
R6I = 'as search patterns in a header (02:30:16)'
R6J = '| 6 | logged 2026-12-10 02:39:44 and 02:40:58 | errors of the report found by the subagent'
R6K = 'and the third version as first generated (2026-12-10 02:20:05)'
R6L = 'named a state check at 01:54:21 that its logs do not record'
R7A = '| 7 | logged 2026-12-10 03:12:58 | possible breach of the path rule'
R7B = 'the labels of two displays (03:07:23, 03:09:46)'
REV = '[Thu Dec 10 03:22:02 UTC 2026] Phase 7, possible breaches of the path rule (scratch and repository files by complete path'
RV1 = ('| 1 | logged 2026-12-10 03:22:02 | possible breach of the path rule, found on review in Phase 7: one clock label '
       '(2026-12-09 23:20:07) named a scratch file by bare name |')
RV2 = ('| 2 | logged 2026-12-10 03:22:02 | possible breach of the path rule, found on review in Phase 7: one clock label '
       '(2026-12-09 23:35:04) named a repository file by bare name |')
RV4 = ("| 4 | logged 2026-12-10 03:22:02 | possible breaches of the path rule, found on review in Phase 7: three clock "
       "labels (01:02:47, 01:11:37, 01:14:35) named scratch files by bare name; the closing lines of the log copies of "
       "the first staging tree give the copies' destinations in the map's repository-relative form |")
RV5 = ("| 5 | logged 2026-12-10 03:22:02 | possible breaches of the path rule, found on review in Phase 7: two clock "
       "labels (01:44:12, 01:52:58) and two step-log entries named files by bare name; the closing lines of the second "
       "staging tree's log copies, as in Phase 4 |")
RV6 = ("| 6 | logged 2026-12-10 03:22:02 | possible breaches of the path rule, found on review in Phase 7: four clock "
       "labels (02:20:05, 02:43:34, 02:43:37, 02:45:40) named scratch files by bare name; the log entry of 02:39:44 "
       "named the accepted module by bare name; the closing lines of the third staging tree's log copies, as in "
       "Phase 4 |")
RV7 = ('| 7 | logged 2026-12-10 03:22:02 | possible breaches of the path rule, found on review: two clock labels '
       '(03:14:59, 03:15:03) named scratch files by bare name |')
GCH = 'and on 2026-12-10 at 01:18:02, 01:55:25 and 02:53:03 GMT'
GCN = "with 18, 19, 20, 20, 20, 20 and 20 status entries (items G, G', G'' and G''')"
NEW = [
    ('fourth version, 2026-12-10', 'CLK', 'Phase 7 start (coordinator message received), digest check of the thirteen inputs: Thu Dec 10'),
    (GCH, 'ADD2', 'State check after Phase 5, 2026-12-10 01:55:25: 20 status entries'),
    (GCH, 'ADD3', 'State check of 2026-12-10 02:53:03, after your Phase 6 hand-back: 20 status'),
    (GCN, 'ADD3', 'with 18, 19, 20, 20, 20, 20 and 20 status entries'),
    (SC, 'CLK', 'Phase 5 step 4 state check (read-only): Thu Dec 10 01:50:54'),
    (SC, 'CLK', 'Phase 6 step 0 preflight (read-only): Thu Dec 10 02:15:53'),
    (SC, 'CLK', 'Phase 6 step 4 state check (read-only): Thu Dec 10 02:46:06'),
    (SC, 'CLK', 'Phase 7 step 0 preflight (read-only): Thu Dec 10 03:06:31'),
    (SC, 'P5SC', 'status_p5_step4.txt): 20; identical'),
    (SC, 'P6PRE', 'status_p6_step0.txt): 20; identical'),
    (SC, 'P6SC', 'status_p6_step4.txt): 20; identical'),
    (SC, 'P7PRE', 'status_p7_step0.txt): 20; identical'),
    (ROW1, 'CND', C6F), (ROW1, 'CND', C7),
    (ROW2, 'ADD2', 'messages with more than one tool call 0'), (ROW2, 'ADD3', 'no message with more than one tool call'),
    (ROW3, 'CND', C6F), (ROW3, 'CND', C7),
    (ROW4, 'ADD2', 'commands with a second cd 0'), (ROW4, 'ADD3', 'every Bash command with the leading cd and none with another cd'),
    (ROW5, 'CND', C6F), (ROW5, 'CND', C7),
    (ROW6, 'ADD2', 'commands naming a repository path in relative form 0'),
    (ROW6, 'ADD3', 'none names a repository path in relative form'),
    ("it held 25 items when this version was generated (items J, J', J'' and J''')", 'ADD3',
     "The session's failures list holds 25 items"),
    (V1A, 'ADD2', '2026-12-09 22:45:10, before the first brief: lines 126 to 260 of the accepted'),
    (V1A, 'P6D1', '126:namespace TurmiteLean.Highways.PlateauFirstContactVisitCount'),
    (V1A, 'P6D1', '259:private theorem history_label_succ'),
    (V1B, 'ADD2', '2026-12-09 22:54:56: lines 232 to 236 and 254 to 258'),
    (V1B, 'ADD2', '2026-12-09 23:23:12: lines 236 to 256 of it'),
    (V1B, 'ADD2', '2026-12-09 23:32:28: lines 222 to 234 of it'),
    (V1B, 'ADD2', '2026-12-10 01:22:41: lines 236 to 256 of it again'),
    (V8, 'P6D1', 'Compiled TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean'),
    (V8, 'P6D1', 'Compiled TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean'),
    (V8, 'ADD2', 'its lines 241, ShortestGap.lean, and 257, VisitCount.lean'),
    ('and those of runs 2 to 6', 'P6D1', '/private/tmp/claude-501/s/287161708042/scratchpad/agv/record_f2f3_run.txt: 2'),
    ('and those of runs 2 to 6', 'P6D2', 'record_trc_run.txt:194:Compiled TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean'),
    ('and those of runs 2 to 6', 'ADD2', '`Compiled` lines per captured output, runs 1 to 7: 258, 2, 1, 1, 2, 2, 2'),
    (W7, 'ADD3', 'three of the six lie in the closure of the new modules (FirstContact, TopRightCell, SouthSide) and three outside it (MaskArcs, SlideFailure, SharedBaseCurve)'),
    (W7, 'P6D2', 'record_f2f3_run.txt:295:Compiled TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean'),
    (W7, 'P6D2', 'record_f2f3_run.txt:302:Compiled TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean'),
    (W7, 'P6D2', 'record_trc_run.txt:194:Compiled TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean'),
    (W7, 'P6D2', 'record_lrs_run.txt:200:Compiled TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean'),
    (W7, 'P6D2', 'record_sss_run.txt:209:Compiled TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean'),
    (W7, 'P6D2', 'record_sss_run.txt:213:Compiled TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean'),
    (E1A, 'STP', 'Read in full: /private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_open/brief_agv.md (425 lines)', 19),
    (E1A, 'STP', '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count/check_outputs.py)', 43),
    (E1B, 'STP', 'PlateauFirstContactVisitCount/ShortestGap.lean (505, whole file);', 22),
    (E1B, 'STP', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/TilingConnectivity.lean (22);', 23),
    (E1B, 'STP', 'Read in part: SouthSide.lean 1-30, 336-377; TopRightCell.lean 1-20, 110-164; StoppedShadow.lean 1-20, 90-164; FirstContact.lean 1-25, 244-284; Bounds.lean 1-12, 50-114;', 24),
    (E1B, 'STP', 'Contact.lean 1-12, 44-63; Shadow.lean 40-71; AdmissibleChange.lean 55-154; Symbols.lean 80-125; Companions.lean 1-50, 85-99; Lap.lean 140-189; ContactPersistence.lean 1-60;', 25),
    (E1C, 'ADD2', 'the statement of topRight_cell_ne_first_contact (head line 262, body from line 278)'),
    (E1C, 'ADD2', 'onGamma_lap_confined (head line 93, body from line 94)'),
    (E1D, 'D3', '== ShortestGap.lean lines 236-256 (proof of the private shares_of_onGamma_succ)'),
    (E1D, 'P6D1', '222:private theorem shares_of_onGamma_succ'),
    (E1E, 'V1T', OLD_SENTENCE),
    (E1E, 'V2T', OLD_SENTENCE),
    (R6A, 'FAI', 'at 02:19:38 UTC 2026-12-10'),
    (R6A, 'FAI', '[Thu Dec 10 02:28:32 UTC 2026] Phase 6, a check that printed FAIL'),
    (R6B, 'FAI', 'because it tests the Phase 5 limit of 5,400 prose words in the ten sections (draft 13: 5,422; the Phase 6 brief allows 5,500)'),
    (R6C, 'CLK', 'my last command before it was the Task B display of 02:21:41 UTC 2026-12-10); logged at once: Thu Dec 10 02:28:32'),
    (R6S, 'ADD3', 'one in Phase 6 (record stamp 2026-12-10T02:21:41'),
    (R6D, 'CND', 'my two Read calls after the command of 02:28:32 and before the command of 02:30:16'),
    (R6E, 'CND', '[Thu Dec 10 02:30:16 UTC 2026] Addition to my compaction entry of 02:28:32'),
    (R6F, 'CND', 'Addition to my compaction entry of 02:28:32 UTC 2026-12-10 (logged late, here)'),
    (R6G, 'FAI', '[Thu Dec 10 02:28:32 UTC 2026] Phase 6, possible breach of the path rule'),
    (R6G, 'FAI', '[Thu Dec 10 02:38:44 UTC 2026] Phase 6, three further possible breaches'),
    (R6H, 'FAI', 'my Task B display of 02:21:41 UTC 2026-12-10 printed'),
    (R6H, 'FAI', 'my displays of 02:33:52 and 02:37:13 UTC 2026-12-10 printed'),
    (R6I, 'FAI', 'my display of 02:30:16 UTC 2026-12-10 named two inherited files by bare name'),
    (R6J, 'FAI', '[Thu Dec 10 02:39:44 UTC 2026] Phase 6, an error of fact in my report text'),
    (R6J, 'FAI', '[Thu Dec 10 02:40:58 UTC 2026] Phase 6, a second error'),
    (R6K, 'CLK', 'Phase 6 Task A: main_text_v3.md generated from template v15: Thu Dec 10 02:20:05'),
    (R6L, 'FAI', 'my logs hold for 01:54:21 only the clock line'),
    (R7A, 'FAI', '[Thu Dec 10 03:12:58 UTC 2026] Phase 7, possible breach of the path rule'),
    (R7B, 'FAI', 'the labels of my displays of 03:07:23 and 03:09:46 UTC 2026-12-10'),
    (RV1, 'FAI', REV), (RV1, 'FAI', 'Phase 1 one (2026-12-09 23:20:07)'),
    (RV2, 'FAI', REV), (RV2, 'FAI', 'Phase 2 one (2026-12-09 23:35:04, a repository file)'),
    (RV4, 'FAI', REV), (RV4, 'FAI', 'Phase 4 three (2026-12-10 01:02:47, 01:11:37, 01:14:35)'),
    (RV4, 'FAI', "give the placed copies' destinations in the repository-relative form of the staging maps"),
    (RV5, 'FAI', REV), (RV5, 'FAI', 'Phase 5 two (01:44:12, 01:52:58)'), (RV5, 'FAI', 'lines 372 and 375 (Phase 5'),
    (RV6, 'FAI', REV), (RV6, 'FAI', 'Phase 6 four (02:20:05, 02:43:34, 02:43:37, 02:45:40)'),
    (RV6, 'FAI', 'the entry of 02:39:44 (Phase 6'),
    (RV7, 'FAI', REV), (RV7, 'FAI', 'Phase 7 two (03:14:59, 03:15:03)'),
]
E = [(RENAME.get(e[0], e[0]),) + tuple(e[1:]) for e in entries_of_version_2() if e[0] not in REMOVE] + NEW

NUM = re.compile(r'(?<![A-Za-z_\d])\d[\d,.:–\-]*\d(?![A-Za-z_\d])|(?<![A-Za-z_\d.,:–\-])\d(?![A-Za-z_\d])')
EXEMPT = re.compile(r'(?:sections?|Phases?|Phase|and|to|section) $')


def exempt_reason(seg, masked, a, b, token):
    """Numbers that are labels or constants of a mathematical expression, not figures."""
    if seg.startswith('#'):
        return 'heading number'
    if seg.startswith('|') and seg.split('|')[1].strip() == token:
        return 'table row label (phase, run or index)'
    before = masked[max(0, a - 9):a]
    if re.search(r'run $', before):
        return 'run label'
    if re.search(r'Addendum $', before):
        return 'name'
    if re.search(r'Section $', before):
        return 'section reference'
    if token == '1' and re.search(r'difference $', masked[max(0, a - 12):a]):
        return 'constant of a mathematical expression'
    if token in ('0', '1') and re.search(r'(?:[=≤≥<>+−]|count|row ≥) ?$', masked[max(0, a - 8):a]):
        return 'constant of a mathematical expression'
    return None


def read(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read()


def squash(text):
    return ' '.join(text.split())


def joined_text(lines):
    out, para, fence = [], [], False
    for line in lines:
        if line.startswith('```'):
            fence = not fence
            out.append(' '.join(para))
            para = []
            continue
        if fence or line.startswith('>'):
            continue
        if not line.strip() or line.startswith('|') or line.startswith('#'):
            out.append(' '.join(para))
            para = []
            out.append(line.strip())
            continue
        para.append(line.strip())
    out.append(' '.join(para))
    return [squash(s) for s in out if s.strip()]


def main(text_path, out_path):
    segs = joined_text(read(text_path).split('\n'))
    whole = '\n'.join(segs)
    report, failures = [], 0
    cache = {}
    for entry in E:
        fragment, key, needle = entry[0], entry[1], entry[2]
        line_no = entry[3] if len(entry) > 3 else None
        frag_ok = squash(fragment) in whole
        if key not in cache:
            lines = read(SRC[key]).split('\n')
            if key in WINDOWS:
                lo, hi = WINDOWS[key]
                lines = [line if lo <= k <= hi else '' for k, line in enumerate(lines, 1)]
            cache[key] = lines
        lines = cache[key]
        if line_no is not None:
            src_line = lines[line_no - 1] if 0 < line_no <= len(lines) else ''
            ok = squash(needle) in squash(src_line)
            where = f'{SRC[key]} line {line_no}: {src_line.strip()[:110]}'
        else:
            flat = squash('\n'.join(lines))
            ok = squash(needle) in flat
            hit = next((k for k, line in enumerate(lines, 1) if squash(needle)[:40] in squash(line)), None)
            where = f'{SRC[key]}' + (f' line {hit}: {lines[hit - 1].strip()[:110]}' if hit else ' (needle spans lines)')
        good = frag_ok and ok
        failures += 0 if good else 1
        report.append(f'{"OK  " if good else "FAIL"} «{fragment[:100]}»\n     source {where}'
                      + ('' if frag_ok else '\n     FRAGMENT NOT IN TEXT') + ('' if ok else f'\n     NEEDLE NOT FOUND: {needle[:100]}'))
    covered_total, uncovered, exempt = 0, [], []
    frags = [squash(e[0]) for e in E]
    for seg in segs:
        masked = re.sub(r'`[^`]*`', lambda m: ' ' * len(m.group(0)), seg)
        masked = re.sub(r'«[^«»]*»\[[^\]]*\]', lambda m: ' ' * len(m.group(0)), masked)
        spans = []
        for frag in frags:
            start = seg.find(frag)
            while start >= 0:
                spans.append((start, start + len(frag)))
                start = seg.find(frag, start + 1)
        for match in NUM.finditer(masked):
            a, b = match.span()
            before = masked[max(0, a - 9):a]
            reason = exempt_reason(seg, masked, a, b, match.group(0))
            if any(s <= a and b <= e for s, e in spans):
                covered_total += 1
            elif EXEMPT.search(before) or re.search(r'(?:section|sections|Phase|Phases) [\d.]+(?: (?:to|and) )?$',
                                                    masked[max(0, a - 20):a]):
                exempt.append(f'section or phase reference: {masked[max(0, a - 20):b].strip()}')
            elif reason:
                exempt.append(f'{reason}: …{masked[max(0, a - 20):b + 3].strip()}')
            else:
                uncovered.append(f'{match.group(0)!r} in: …{seg[max(0, a - 50):b + 30]}…')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write(f'claims of {text_path}: every number, time and digest with the file it comes from\n')
        handle.write(f'entries: {len(E)}; failures: {failures}\n\n')
        handle.write('\n'.join(report) + '\n\n')
        handle.write(f'numbers outside code spans and tagged quotations: covered by an entry {covered_total}; exempt '
                     f'{len(exempt)} (section or phase references, heading numbers, table row labels, run labels, names '
                     f'and constants of mathematical expressions; each with its reason below); uncovered '
                     f'{len(uncovered)}\n')
        for item in uncovered:
            handle.write(f'UNCOVERED {item}\n')
        for item in exempt:
            handle.write(f'exempt, {item}\n')
    print(f'entries {len(E)}, failures {failures}; numbers covered {covered_total}, exempt {len(exempt)}, '
          f'uncovered {len(uncovered)}')
    for item in uncovered[:80]:
        print('UNCOVERED', item)
    for line in report:
        if line.startswith('FAIL'):
            print(line)


main(sys.argv[1], sys.argv[2])
