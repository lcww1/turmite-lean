"""make_claims_v3.py — the claims list of the report's third version, by script (Phase 6; a copy of make_claims_v2.py
with the line overrides moved to the third version's lines and its new tokens added). Subagent scratch tool.

Usage: python3 -I make_claims_v3.py TEXT OUTPUT

Text processing only; it starts no process and writes OUTPUT (exclusive creation). It finds every number (digits or
a number word from two to twenty), every time and date and every commit id or digest of TEXT and gives each the
source it comes from, or marks it UNSOURCED (exit status 1 if any is). Wholesale attributions: the code blocks (each
copied by the generator from a named source), the snapshot table and the inventory table (made by the generator), the
tagged quotations (checked by the quotation check) and the declaration citations (checked by the citation check).
Rules for the rest, in this order: a literal of the table LITERALS below; an override for one line of the second
version (the table LINE_SOURCES); a heading; four record-line numbers of sections 3 and 7; in sections 4 and 5 every number of the
prose, which is a line or a symbol of the module of that section; a symbol of a formula (a number next to =, +, −,
≤, <, >, %, or a projection like y.2); a section, phase or step reference; then the table SOURCES, keyed by section
and token. Sources are named as in claims_v1.txt: SF = the session's figures (Phase 4 inputs), SF' = their addendum
(Phase 5 inputs), A = the subagent's scratch folder, SS/SB = the two modules, record = the verbatim record.
"""
import re
import sys

LITERALS = [
    ('1084a422924579ab3e9b03bb0c242cd0d50d0721', 'record line 14; A/steps_log.txt line 10; SF A2'),
    ('487ffcd11f38bab625d25d65bd7c666d5d6701fd', 'record line 14; A/steps_log.txt line 10; SF A2'),
    ('b771be742916f7dd9bdb512bec77cbcb2bdde769d637e3b68d2f7c87438ce2a4', 'SF A4; A/reconcile_p4.txt line 23'),
    ('922f65b41b266cbbfa3b315ed4aeebb3a95e92285188f0d7c26a4ca67ade8f46', 'SF B1'),
    ('fefbe1b4d0660e44fb1257d889e93a4126951f3ebe981e9d67e1804afa845faf', 'A/steps_log.txt line 46; SF C5'),
    ('5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f', 'A/steps_log.txt line 83; SF C5'),
    ('fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813', 'SF D3'),
    ('e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c', 'record line 69; SF A3'),
    ('1084a422', 'the baseline commit (record line 14)'),
    ('2026-12-06', 'the times convention (SF header; A/clock.txt)'),
    ('2026-12-07', 'the times convention (SF header; A/clock.txt)'),
    ('4.34.1', 'A/steps_log.txt lines 17-18 (lake env lean --version); REPO/lean-toolchain'),
    ('Mac14,2', 'SF A2'),
    ('136.0', 'SF D1'),
]
SOURCES = {
    # section 2
    ('2', '12:00'): 'the times convention (SF header)',
    ('2', '23:00:24–23:00:25'): 'A/steps_log.txt line 4; A/clock.txt line 2',
    ('2', '22:43:44'): 'SF A2', ('2', '17'): 'SF A2', ('2', '22:47:47'): 'SF A4',
    ('2', '73'): 'SF A4; A/reconcile_p4.txt line 22', ('2', '11'): 'SF A4', ('2', '62'): 'SF A4',
    ('2', '13,740'): 'SF A4; A/reconcile_p4.txt line 22',
    ('2', 'seven'): 'A/steps_log.txt line 99 (five driver files) and lines 53, 83 (two modules); snapshot table',
    ('2', 'five'): 'A/steps_log.txt lines 75, 90, 99, 105, 111 (the five state checks)',
    ('2', 'two'): 'the commission\'s two review sentences (record line 14)',
    # section 3
    ('3', 'three'): 'SS lines 350-358 (the three conjuncts); record lines 26-27',
    ('3', 'four'): 'SB lines 220-221 (the four common hypotheses)',
    ('3', 'two'): 'SF C1 (the two fixed propositions); record line 40',
    ('3', 'Two'): 'SF C1 and A/conform.lean (two files)',
    ('3', '234'): 'SB line 234',
    ('3', '22:53:39'): 'SF C1', ('3', '23:20:44'): 'SF C1', ('3', '23:25:03'): 'SF C1',
    ('3', '23:45:46–23:45:50'): 'SF C1', ('3', '23:56:03–23:56:07'): 'SF C1',
    ('3', 'eleven'): 'SF C1', ('3', 'nine'): 'SF C1',
    ('3', '0'): 'SF C1 (the session\'s runs, exit 0); A/steps_log.txt lines 60 and 89 (the subagent\'s runs, exit 0)',
    ('3', '23:29:24'): 'A/clock.txt line 7',
    ('3', '23:29:46–23:29:49'): 'A/steps_log.txt line 60', ('3', '23:53:37–23:53:39'): 'A/steps_log.txt line 89',
    # section 7
    ('7', '23:21:01–23:21:04'): 'A/dev_A_01.txt', ('7', '23:21:37–23:21:41'): 'A/steps_log.txt line 44',
    ('7', '23:23:22–23:23:26'): 'A/lean_SouthSide.txt', ('7', '23:25:12–23:25:14'): 'A/dev_B_01.txt',
    ('7', '23:25:29–23:25:30'): 'A/steps_log.txt line 51', ('7', '23:28:35–23:28:38'): 'A/lean_SharedBaseCurve.txt',
    ('7', '23:28:58'): 'A/build_repository.txt', ('7', '23:51:55–23:51:59'): 'A/steps_log.txt line 85',
    ('7', '23:52:26–23:52:29'): 'A/steps_log.txt line 86',
    ('7', '23:52:49–23:52:50'): 'A/lean_SouthSide_2.txt and A/lean_SharedBaseCurve_2.txt',
    ('7', '23:52:57–23:52:58'): 'A/build_repository_2.txt',
    ('7', '00:35:34'): 'A/record_build_start.txt, A/record_build_exit.txt; A/steps_log.txt line 110',
    ('7', '190'): 'A/steps_log.txt line 109; SF F3', ('7', '201'): 'A/steps_log.txt line 109; SF F3',
    ('7', '185'): 'A/steps_log.txt lines 51, 86 and 109; SF F3', ('7', '205'): 'A/steps_log.txt line 109; SF F3',
    ('7', '209'): 'A/steps_log.txt line 109; SF F3', ('7', '213'): 'A/steps_log.txt line 109; SF F3',
    ('7', '63'): 'SF B1', ('7', '4,191'): 'SF B1; A/reconcile_p4.txt line 25', ('7', '22:52:13–22:52:17'): 'SF B1',
    ('7', 'four'): 'SF C2 (four comparisons); A/steps_log.txt lines 76, 90, 99, 111 (four shasum runs)',
    ('7', '66'): 'A/steps_log.txt line 82', ('7', '69'): 'A/steps_log.txt line 82',
    ('7', '25,457'): 'A/steps_log.txt line 46; SF C5', ('7', '25,460'): 'A/steps_log.txt line 83; SF C5',
    ('7', '00:08:00–00:08:04'): 'A/clock.txt lines 26-27; A/steps_log.txt line 95',
    ('7', '28'): 'A/steps_log.txt line 95', ('7', '91'): 'A/steps_log.txt line 95',
    ('7', '00:09:01–00:09:15'): 'A/steps_log.txt line 96; A/clock.txt line 28',
    ('7', '00:34:44–00:34:52'): 'A/record_ssc_start.txt, A/record_ssc_exit.txt; A/steps_log.txt line 109',
    ('7', 'five'): 'A/steps_log.txt lines 96 and 109 (five outputs); SF E1 (five files)',
    ('7', '39'): 'A/steps_log.txt lines 65, 97; the inventory table; SF D2, D5',
    ('7', '2'): 'A/steps_log.txt lines 65, 97 (2 public); A/controls/results.txt (2 shell runs)',
    ('7', '23'): 'A/steps_log.txt lines 65, 97', ('7', '14'): 'A/steps_log.txt lines 65, 97',
    ('7', '27'): 'A/steps_log.txt lines 65, 97', ('7', '12'): 'A/steps_log.txt lines 65, 97',
    ('7', 'eight'): 'REPO/scripts/plateau_south_support_side/check_outputs.py lines 10-11 and 108-109',
    ('7', '42'): 'A/controls/results.txt; A/steps_log.txt line 98',
    ('7', '40'): 'A/controls/results.txt (27 check and 13 scan runs); A/steps_log.txt line 98',
    ('7', '3'): 'A/controls/results.txt (C17a, C17b, C18); A/steps_log.txt line 98',
    ('7', '68'): 'SF E2', ('7', '71'): 'SF E2', ('7', 'three'): 'SF E2 (three limits); SF D3 (three axioms)',
    ('7', '23:56:30–23:56:31'): 'SF D1', ('7', '23:56:43–23:59:22'): 'SF D1', ('7', '184'): 'SF D1',
    ('7', '182'): 'SF D1', ('7', '26,425,726'): 'SF D3', ('7', '3,514'): 'SF D3',
    ('7', '0'): 'SF D4 (exit codes); A/record_*_exit.txt (exit 0)', ('7', '101'): 'SF D4', ('7', '1'): 'SF D4',
    ('7', '23:31:44'): 'SF D5; A/reconcile_p4.txt line 16', ('7', '23:53:47'): 'SF D5; A/reconcile_p4.txt line 17',
    ('7', '23:59:06'): 'SF D5',
    ('7', '00:27:34–00:31:19'): 'A/record_parity_start.txt, A/record_parity_exit.txt; A/steps_log.txt line 103',
    ('7', '00:32:44–00:32:58'): 'A/record_f2f3_start.txt, A/record_f2f3_exit.txt; A/steps_log.txt line 106',
    ('7', '00:33:28–00:33:37'): 'A/record_trc_start.txt, A/record_trc_exit.txt; A/steps_log.txt line 107',
    ('7', '00:34:06–00:34:14'): 'A/record_lrs_start.txt, A/record_lrs_exit.txt; A/steps_log.txt line 108',
    ('7', '1,182'): 'A/steps_log.txt line 103; SF F1', ('7', '308'): 'A/steps_log.txt line 106; SF F3',
    ('7', '200'): 'A/steps_log.txt line 107; SF F3', ('7', '206'): 'A/steps_log.txt line 108; SF F3',
    ('7', 'fourteen'): 'A/steps_log.txt line 104; SF F1, F4', ('7', 'six'): 'SF F4',
    ('7', 'two'): 'the two modules / two signatures / two Lean files (SS, SB, the driver)',
    # section 8
    ('8', '22:47:17–22:47:28'): 'SF A3', ('8', '9,982'): 'SF A2, A3; A/steps_log.txt lines 76, 90, 99, 111',
    ('8', '822'): 'SF A2', ('8', '1,321'): 'SF A2', ('8', '9,261'): 'SF A3', ('8', '113'): 'SF A3, B\'',
    ('8', '1,514'): 'SF A3', ('8', '17'): 'SF B\'\'', ('8', '02:07:52'): 'SF\' B\'', ('8', '03:00:16'): 'SF\'\' B\'\'',
    ('8', 'four'): 'SF\' B\' (four new entries); A/steps_log.txt lines 76, 90, 99, 111 (four runs)',
    ('8', '23:33:41–23:33:45'): 'A/tracked_check_meta.txt; A/steps_log.txt line 76',
    ('8', '23:54:10–23:54:14'): 'A/statecheck_p1b.txt (its two date readings); A/steps_log.txt line 90',
    ('8', '00:14:30–00:14:34'): 'A/statecheck_p2.txt (its two date readings); A/steps_log.txt line 99',
    ('8', '00:36:03–00:36:07'): 'A/statecheck_p3.txt (its two date readings); A/steps_log.txt line 111',
    ('8', 'five'): 'A/steps_log.txt line 99 (five driver files)', ('8', 'two'): 'the two modules (SS, SB)',
    ('8', 'three'): 'SF A3 (three baseline lists)',
    # section 9
    ('9', '113'): 'SF A3; SF\' N\'', ('9', 'two'): 'the two parts of the arc-entry helper (SS, SB)',
    ('9', 'three'): 'SF E2 (the session\'s three limits)',
    ('9', '00:50:06'): 'SF\' A\'', ('9', '01:05:12'): 'SF\' A\'', ('9', '01:05:34'): 'A/clock.txt line 54',
    ('9', '01:06:27'): 'A/conduct.txt (entry of 01:06:27)', ('9', '01:05:40'): 'SF\' A\'',
    ('9', '01:06:37'): 'SF\' A\'', ('9', '01:44:59'): 'A/conduct.txt (breach of 01:44:59)', ('9', '01:44:36'): 'SF\' A\'',
    ('9', '01:55:16'): 'A/conduct.txt (breach of 01:55:16)', ('9', '01:55:06'): 'SF\' A\'',
    ('9', '02:06:01'): 'A/failures.txt (entry of 02:06:01)', ('9', '13'): 'A/failures.txt (entry of 02:06:01)',
    ('9', '02:32:10'): 'A/conduct.txt and A/clock.txt (entries of 02:32:10)',
    ('9', '23:00:42'): 'A/failures.txt line 2; A/clock.txt line 2', ('9', '23:10:03'): 'A/failures.txt line 2; A/clock.txt line 3',
    ('9', '23:34:32'): 'A/clock.txt line 11; A/steps_log.txt line 74', ('9', '23:36:44'): 'A/clock.txt line 12; A/conduct.txt lines 17-24',
    ('9', '23:36:54'): 'A/conduct.txt line 26', ('9', '00:07:33'): 'A/conduct.txt line 34; A/clock.txt line 25',
    ('9', '00:08:14'): 'A/failures.txt line 4', ('9', '00:15:08'): 'A/conduct.txt lines 36-40; A/clock.txt line 32',
    ('9', '00:27:24'): 'A/clock.txt line 35; A/relative_paths_in_logs.txt', ('9', '00:32:34'): 'A/clock.txt line 38; A/relative_paths_in_logs.txt',
    ('9', '00:36:24'): 'A/clock.txt line 49; A/conduct.txt lines 43-47',
    ('9', '5'): 'A/conduct.txt (entries of 00:07:33, 01:44:59, 01:55:16 and 02:32:10); SF\' A\'',
    ('9', '3'): 'A/conduct.txt lines 24, 30, 38, 45 and the Phase 4 hand-back; SF H, SF\' A\' (3 in Phase 1)',
    ('9', 'four'): 'A/conduct.txt (entries of 01:44:59, 01:55:16, 02:32:10); SF\' A\'',
    ('9', '0'): 'A/conduct.txt lines 24, 30, 38, 45; SF H; SF\' A\'',
    ('9', '9'): 'A/conduct.txt line 45', ('9', '6'): 'A/conduct.txt lines 22, 26, 40, 45, 47; A/steps_log.txt lines 74, 102, 105; SF H',
    ('9', 'five'): 'A/conduct.txt line 45 (the five run commands); SF H',
    ('9', '23:33:26'): 'SF H', ('9', '00:32:33'): 'SF H', ('9', '57'): 'SF\' A\'',
    ('9', '24'): 'SF\' J\' (Phase 5 input my_failures.txt, 24 items)',
    ('9', 'thirteen'): 'A/steps_log.txt lines 29-39 (thirteen files marked "full")',
    ('9', '116'): 'SF\' K\'', ('9', '120'): 'SF\' K\'',
    ('9', 'ten'): 'A/steps_log.txt line 70', ('9', 'four '): 'A/steps_log.txt line 70',
    # section 10
    ('10', '19'): 'the run commands of the Phase 3 brief (lines 110-149); A/controls/raw_log.txt',
}
# Overrides for one line of the third version (main_text_v3.md; lines 1 to 808 are numbered as in the second) where a
# token's section-wide source would be wrong;
# they are checked first, after the wholesale attributions.
LINE_SOURCES = {
    (40, '11'): 'SF A4 (the 11-line header of the record)',
    (187, 'four'): 'record line 40 (the commission\'s four items: support, persistence, lap membership, attachment)',
    (569, '0'): 'the subagent\'s build and compile outputs (A/dev_A_01.txt, A/dev_B_01.txt, A/lean_*.txt, '
                'A/build_*.txt; A/steps_log.txt lines 43-56 and 84-88)',
    (594, 'two'): 'SF B1', (595, '0'): 'SF B1', (596, 'four'): 'SF C2',
    (612, 'two'): 'REPO/scripts/plateau_south_support_side/KernelAudit.lean lines 1-2 and 21-24',
    (616, 'four'): 'A/steps_log.txt line 95', (617, 'five'): 'SF E1',
    (619, '0'): 'A/steps_log.txt lines 96 and 109', (619, 'five'): 'A/steps_log.txt line 109; SF F3',
    (671, '39'): 'A/controls/results.txt (39 rows as required); A/steps_log.txt line 98',
    (678, '0'): 'SF E3', (685, '0'): 'SF D1', (686, 'two'): 'SF D1', (689, 'three'): 'SF D3', (690, '0'): 'SF D3',
    (693, '39'): 'SF D5',
    (718, '0'): 'A/record_parity_exit.txt', (719, '0'): 'A/record_f2f3_exit.txt',
    (720, '0'): 'A/record_trc_exit.txt', (721, '0'): 'A/record_lrs_exit.txt',
    (723, 'fourteen'): 'A/steps_log.txt line 104; SF F1', (723, 'five'): 'A/steps_log.txt lines 106-108; SF F2',
    (726, '1'): 'the run number (run 1, the accepted verifier\'s run of record: A/record_parity_*; SF F4)',
    (746, 'four'): 'SF\' B\' (the four new status entries)',
    (747, 'four'): 'A/steps_log.txt lines 76, 90, 99, 111 (the four shasum -c runs)',
    (760, 'three'): 'record lines 53-55 (the first three bullets of the commission\'s section 3)',
    (777, 'two'): 'SS, SB (the two new modules); KernelAudit.lean lines 21-24',
    (794, 'two'): 'A/clock.txt lines 11-12; A/steps_log.txt line 74; A/conduct.txt lines 22-26',
    (795, '1'): 'a step number of the subagent\'s Phase 1 (A/steps_log.txt lines 21-39, step 1)',
    (796, 'five'): 'A/conduct.txt line 26', (796, 'four'): 'A/conduct.txt line 26',
    (797, 'two'): 'A/conduct.txt line 34',
    (800, 'three'): 'A/clock.txt lines 35, 38, 49; A/relative_paths_in_logs.txt; A/conduct.txt lines 45-47',
    (801, 'two'): 'SF\' A\'', (804, 'two'): 'SF\' A\'',
    (805, 'two'): 'A/conduct.txt (breach of 01:44:59); SF\' A\'', (806, 'two'): 'A/conduct.txt (breach of 01:55:16); SF\' A\'',
    (808, '3'): 'the Phase 4 hand-back and A/final/main_text_v1.md, 9(d)', (808, 'two'): 'SF\' A\'',
    # third version: section 2, the 9(d) rows of Phases 5 and 6, the counts paragraph and 9(f), at their new lines
    (43, 'seven'): 'A/steps_log.txt lines 75, 90, 99, 105, 111; A/statecheck_p4.txt; A/statecheck_p5.txt (the seven '
                   'state checks, each with diff --stat empty)',
    (809, '02:50:55'): 'A/conduct.txt and A/clock.txt line 69 (breach of 02:50:55)', (809, '02:50:43'): 'SF\'\' A\'\'',
    (810, '02:54:04'): 'A/clock.txt line 71', (810, '40'): 'A/clock.txt line 71 (text line 40 of the second version)',
    (810, '11'): 'A/clock.txt line 71 (the token 11)',
    (811, '03:16:18'): 'A/conduct.txt and A/clock.txt (the correction of 03:16:18)', (811, '23:33:26'): 'SF H; SF\'\' P\'\'',
    (813, '6'): 'A/conduct.txt (entries of 00:07:33, 01:44:59, 01:55:16, 02:32:10 and 02:50:55)',
    (813, 'four'): 'A/conduct.txt (entries of 01:44:59, 01:55:16 and 02:32:10)',
    (814, '6'): 'SF\'\' A\'\'', (815, '0'): 'A/conduct.txt lines 24, 30, 38, 45; SF H; SF\' A\'; SF\'\' A\'\'',
    (815, '03:16:18'): 'A/conduct.txt and A/clock.txt (the correction of 03:16:18)',
    (815, '9'): 'A/conduct.txt line 45 and the correction of 03:16:18',
    (816, 'five'): 'A/conduct.txt line 45 (the five run commands)', (816, 'four'): 'A/conduct.txt line 45 (four comparison commands)',
    (817, '6'): 'A/conduct.txt lines 22, 26, 40, 45, 47; A/steps_log.txt lines 74, 102, 105',
    (817, '1'): 'A/conduct.txt (the correction of 03:16:18); A/statecheck.txt lines 14-16',
    (818, '23:33:26'): 'SF H; SF\'\' P\'\'', (819, '3'): 'SF H; SF\'\' A\'\', P\'\'',
    (820, '6'): 'SF H; SF\'\' A\'\', P\'\'', (820, '0'): 'SF H; SF\' A\'; SF\'\' A\'\'',
    (821, '57'): 'SF\' A\'', (821, '34'): 'SF\'\' A\'\'',
    (823, '24'): 'SF\' J\' (Phase 5 input my_failures.txt, 24 items)',
    (824, '28'): 'SF\'\' J\'\' (Phase 6 input my_failures.txt, 28 items)',
    (839, 'three'): 'A/steps_log.txt line 70', (839, 'four'): 'A/steps_log.txt line 70', (844, 'three'): 'SF K',
}
NUMWORDS = ['two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve', 'thirteen',
            'fourteen', 'fifteen', 'sixteen', 'seventeen', 'eighteen', 'nineteen', 'twenty']
TOKEN = re.compile(r'\b[0-9a-f]{40}\b|\b[0-9a-f]{64}\b|\b\d{2}:\d{2}(?::\d{2})?(?:–\d{2}:\d{2}(?::\d{2})?)?'
                   r'|\b\d[\d,]*(?:\.\d+)*\b|\b(?:' + '|'.join(NUMWORDS) + r')\b', re.I)
OPS = '=+−-≤≥<>%×'


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: make_claims_v3.py TEXT OUTPUT')
    text = open(sys.argv[1], encoding='utf-8').read()
    masked = [None] * len(text)

    def mask(a, b, why):
        for i in range(a, b):
            if masked[i] is None:
                masked[i] = why
    # code blocks and wholesale tables
    lines = text.split('\n')
    pos = 0
    in_code = False
    block_start = 0
    starts = []
    for ln in lines:
        starts.append(pos)
        pos += len(ln) + 1
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('```'):
            j = i + 1
            while j < len(lines) and not lines[j].startswith('```'):
                j += 1
            first = lines[i + 1] if i + 1 < len(lines) else ''
            if first.startswith('TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_south_support_side'):
                why = 'code block: REC/focused_south_support_side/plateau_south_support_side_theorem_statements.txt (by script)'
            elif first.startswith('  t(i) ='):
                why = 'code block: record lines 22-27 (by script)'
            elif first.startswith('Run the four inherited drivers'):
                why = 'code block: record lines 62-67 (by script)'
            elif 'Step (a3)' in first:
                why = 'code block: SS helper statements (by script, lines named in the generator output)'
            elif 'Step (b3)' in first:
                why = 'code block: SB helper statements (by script)'
            elif first.startswith('EVIDENCE='):
                why = 'code block: the commands of section 10 (form of the Phase 3 brief\'s run commands)'
            else:
                why = 'code block: UNKNOWN'
            mask(starts[i], starts[j] + len(lines[j]) if j < len(lines) else len(text), why)
            i = j + 1
            continue
        if ln.startswith('| file | lines | bytes | sha256 |') or ln.startswith('| # | kind | module |'):
            j = i
            while j < len(lines) and lines[j].startswith('|'):
                j += 1
            why = ('table: the snapshot of the seven files (by script from the files)' if 'file' in ln
                   else 'table: the inventory (by script from REC/focused_south_support_side/)')
            mask(starts[i], starts[j - 1] + len(lines[j - 1]), why)
            i = j
            continue
        i += 1
    for m in re.finditer(r'«.*?»\[(?:C|M2):[^\]]+\]', text, re.S):
        mask(m.start(), m.end(), 'tagged quotation (quote check)')
    for m in re.finditer(r"`[A-Za-z_][A-Za-z0-9_'.]*`\s*\(\s*`[A-Za-z0-9_./-]+\.lean:\d+`\s*\)", text):
        mask(m.start(), m.end(), 'declaration citation (cite check)')
    for lit, why in LITERALS:
        for m in re.finditer(re.escape(lit), text):
            mask(m.start(), m.end(), 'literal: ' + why)
    # code spans: names, Lean text, or figures in a quoted output line
    span_sources = {
        '`Build completed successfully (183 jobs).`': 'A/steps_log.txt lines 44, 85',
        '`Build completed successfully (185 jobs).`': 'A/steps_log.txt lines 51, 86',
        '`Build completed successfully (35 jobs).`': 'A/build_repository.txt, A/build_repository_2.txt, A/record_build_run.txt',
        '`Checked 3514 declarations with no errors`': 'SF D3',
        '`end 39 105 7373`': 'REC stream trailer; A/steps_log.txt line 97',
        '`nice -n 19`': 'the run commands of the Phase 3 brief; A/controls/raw_log.txt',
    }
    # the code-span search runs on a copy of the text in which the code blocks, fences included, are blanked out
    # (a fence's three backticks would otherwise shift the pairing of the backticks that follow it)
    text_nc = list(text)
    for k in range(len(text)):
        if masked[k] is not None and masked[k].startswith('code block') and text[k] != '\n':
            text_nc[k] = ' '
    text_nc = ''.join(text_nc)
    for m in re.finditer(r'`[^`]+`', text_nc):
        if masked[m.start()] is not None:
            continue
        s = m.group(0)
        if s in span_sources:
            mask(m.start(), m.end(), 'code span: ' + span_sources[s])
        elif any(c.isdigit() for c in s):
            mask(m.start(), m.end(), 'code span: a name, a path or Lean text of a statement (no measured figure)')
        else:
            mask(m.start(), m.end(), 'code span')
    out = []
    unsourced = 0
    counts = {}
    for m in TOKEN.finditer(text):
        tok = m.group(0)
        a = m.start()
        line_no = text.count('\n', 0, a) + 1
        sec = None
        for k in range(line_no - 1, -1, -1):
            if lines[k].startswith('## '):
                sec = lines[k][3:].split('.')[0]
                break
        if masked[a] is not None:
            why = masked[a]
        else:
            before = text[max(0, a - 30):a]
            after = text[m.end():m.end() + 12]
            prev = before.rstrip()[-1:] if before.rstrip() else ''
            nxt = after.lstrip()[:1]
            digits = re.fullmatch(r'\d+', tok) is not None
            # third version: the reference rules come before the line overrides, so that a phase, section or step
            # number on a line that also holds an overridden figure keeps its own label
            if lines[line_no - 1].startswith('#'):
                why = 'a heading number or a symbol of a heading'
            elif lines[line_no - 1].startswith('| ') and a - starts[line_no - 1] == 2:
                why = 'a phase number'
            elif digits and int(tok) <= 6 and (re.search(r'(Phases?|phase) $', before) or
                                               re.search(r'Phases?\s[\db,\s]*(and\s|to\s)?$', before)):
                why = 'a phase number'
            elif re.fullmatch(r'\d+\.\d+', tok) or (digits and (re.search(r'(sections?|Section) $', before) or
                                                              re.search(r'(sections? \d+(, \d+)*,? (and|to) )$', before))):
                why = 'a section reference'
            elif digits and (re.search(r'(steps?) $', before) or re.search(r'steps \d+ (to|and) $', before)):
                why = 'a step reference (the earlier report\'s section 5, or the nanoda check\'s steps: SF D1)'
            elif (line_no, tok.lower()) in LINE_SOURCES or (line_no, tok) in LINE_SOURCES:
                why = LINE_SOURCES.get((line_no, tok), LINE_SOURCES.get((line_no, tok.lower())))
            elif (sec, tok) in (('3', '22'), ('3', '27'), ('7', '62'), ('7', '67')):
                why = 'record lines (the code block that follows)'
            elif sec == '1' and tok.lower() == 'two':
                why = 'the two public theorems (SS line 348, SB line 220)'
            elif sec in ('4', '5') and not re.fullmatch(r'\d{2}:\d{2}.*', tok):
                why = 'the module of section %s (%s): a line number or a symbol of its statements' % (
                    sec, 'SS' if sec == '4' else 'SB')
            elif prev in OPS or nxt in OPS or (before.endswith('.') and re.search(r'[a-z★]\.$', before)):
                why = 'a symbol of a formula (the statements or the commission)'
            elif re.search(r'lines? $', before) and sec in ('3', '7') and tok in ('22', '27', '62', '67'):
                why = 'record lines (the code block that follows)'
            else:
                key = (sec, tok)
                key2 = (sec, tok + ' ')
                if key in SOURCES:
                    why = SOURCES[key]
                elif tok.lower() in NUMWORDS and (sec, tok.lower()) in SOURCES:
                    why = SOURCES[(sec, tok.lower())]
                elif key2 in SOURCES:
                    why = SOURCES[key2]
                else:
                    why = 'UNSOURCED'
                    unsourced += 1
        counts[why.split(':')[0]] = counts.get(why.split(':')[0], 0) + 1
        out.append('line %d: %s -- %s' % (line_no, tok, why))
    out.append('')
    out.append('tokens: %d; unsourced: %d' % (len(out) - 1, unsourced))
    for k in sorted(counts):
        out.append('  %s: %d' % (k, counts[k]))
    with open(sys.argv[2], 'x', encoding='utf-8') as fh:
        fh.write('claims list of %s (make_claims_v3.py)\n' % sys.argv[1] + '\n'.join(out) + '\n')
    for ln in out:
        if 'UNSOURCED' in ln:
            print(ln)
    print(out[-len(counts) - 1])
    sys.exit(1 if unsourced else 0)


main()
