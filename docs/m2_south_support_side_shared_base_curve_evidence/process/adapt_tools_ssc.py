#!/usr/bin/env python3
"""Orchestrator (ssc): copy tools of the previous round (review_lrs) into review_ssc with exact textual
replacements; every replacement must occur (asserted); afterwards each tool is listed with its left-over constants
of an old round. Refuses to overwrite. Text only.
usage: python3 -I adapt_tools_ssc.py <job> [<job> ...]      (job names: the keys of JOBS; 'all-p1' = the Phase 1 set)"""
import pathlib, re, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_lrs'
DST = SP / 'review_ssc'
BASE_OLD = '487ffcd11f38bab625d25d65bd7c666d5d6701fd'
BASE_NEW = '1084a422924579ab3e9b03bb0c242cd0d50d0721'
NEW_OK_OLD = ("NEW_OK='^(docs/m2_lower_row_separation_equality_case_instruction_verbatim\\.md|docs/m2_lower_row_separation_equality_case_report\\.md|"
              "docs/m2_lower_row_separation_equality_case_evidence/.*|TurmiteLean/Highways/PlateauLowerRowSeparation/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_lower_row_separation/[A-Za-z0-9_.]+)$'")
NEW_OK_NEW = ("NEW_OK='^(docs/m2_south_support_side_shared_base_curve_instruction_verbatim\\.md|docs/m2_south_support_side_shared_base_curve_report\\.md|"
              "docs/m2_south_support_side_shared_base_curve_evidence/.*|TurmiteLean/Highways/PlateauSouthSupportSide/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_south_support_side/[A-Za-z0-9_.]+)$'")
TRC_LINE = ('echo "== files under TurmiteLean/Highways/PlateauTopRightCell now (expect the one of the baseline): '
            '$(ls "$REPO/TurmiteLean/Highways/PlateauTopRightCell" | tr \'\\n\' \' \')=="')
CHECK = [
    ('lower-row separation and the equality case v = u + rho + 2 (lrs)',
     'the south support side of c* and a shared base curve at v = u + rho + 2 (ssc)'),
    ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
    ('RP=$SP/review_lrs', 'RP=$SP/review_ssc'), ('BL=$SP/baseline_lrs', 'BL=$SP/baseline_ssc'),
    ('BR=lean/m2-lower-row-separation-equality-case-2026-12-06', 'BR=lean/m2-south-support-side-shared-base-curve-2026-12-06'),
    ('REC=docs/m2_lower_row_separation_equality_case_instruction_verbatim.md',
     'REC=docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md'),
    ('KB=scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh',
     'KB=scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh\n'
     'KC=scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh'),
    ('COMM=$RP/commission_lrs_source_copy.txt', 'COMM=$RP/commission_ssc_source_copy.txt'),
    ('MARK=$RP/MARK_before_launch', 'MARK=$RP/marker_before_subagent_launch'),
    (NEW_OK_OLD, NEW_OK_NEW),
    ('(placed: 62 / 12447 / 6912325395e2c439d632f73900a5f85367447f6b80adf1f8b5818ebcf78b4e03',
     '(placed: 73 / 13740 / b771be742916f7dd9bdb512bec77cbcb2bdde769d637e3b68d2f7c87438ce2a4'),
    (TRC_LINE,
     TRC_LINE + '\n'
     'echo "== files under scripts/plateau_lower_row_separation now (expect the five of the baseline): '
     '$(ls "$REPO/scripts/plateau_lower_row_separation" | tr \'\\n\' \' \')=="\n'
     'echo "== files under TurmiteLean/Highways/PlateauLowerRowSeparation now (expect the one of the baseline): '
     '$(ls "$REPO/TurmiteLean/Highways/PlateauLowerRowSeparation" | tr \'\\n\' \' \')=="'),
    ('for f in "$VER" "$KA" "$KB"; do', 'for f in "$VER" "$KA" "$KB" "$KC"; do'),
    ('all 9510 baseline tracked files', 'all 9982 baseline tracked files'),
    ('archives: 112 directories, 8797 tracked files', 'archives: 113 directories, 9261 tracked files'),
    ('under the 112 archive directories', 'under the 113 archive directories'),
    ('tracked count now (baseline 9510)', 'tracked count now (baseline 9982)'),
    ('branches (expect 108)', 'branches (expect 109)'),
    ('(expect 8d37eba1...0bdd)', '(expect ca31e779...7369)'),
]
NAMES_OLD = "NAMES = ('topRight_cell_not_connected_lower_support', 'singlePass_support_side')"
NAMES_NEW = "NAMES = ('topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')"
NS_OLD = "NS = 'TurmiteLean.Highways.PlateauLowerRowSeparation.'"
NS_NEW = "NS = 'TurmiteLean.Highways.PlateauSouthSupportSide.'"
JOBS = {
    'check.sh': ('check.sh', 'check.sh', CHECK),
    'find_send_stamp.py': ('find_send_stamp.py', 'find_send_stamp.py', []),
    'make_audits_file.sh': ('make_audits_file.sh', 'make_audits_file.sh', []),
    'audit_phase.py': ('audit_phase.py', 'audit_phase.py', [('SP/lrs/', 'SP/ssc/')]),
    'multi_call_messages.py': ('multi_call_messages.py', 'multi_call_messages.py', []),
    'relative_paths.py': ('relative_paths.py', 'relative_paths.py', []),
    'paths_touched.py': ('paths_touched.py', 'paths_touched.py', []),
    'where_decl.py': ('where_decl.py', 'where_decl.py', []),
    'my_calls_since.py': ('my_calls_since.py', 'my_calls_since.py', [('Orchestrator (lrs)', 'Orchestrator (ssc)')]),
    'calls_in_window.py': ('calls_in_window.py', 'calls_in_window.py', []),
    'extract_sent.py': ('extract_sent.py', 'extract_sent.py', []),
    'handback_sentences.py': ('handback_sentences.py', 'handback_sentences.py', []),
    'error_results_ssc.py': ('error_results_lrs.py', 'error_results_ssc.py', [('error_results_lrs.py', 'error_results_ssc.py')]),
    'subagent_compaction_marks_ssc.py': ('subagent_compaction_marks_lrs.py', 'subagent_compaction_marks_ssc.py',
                                         [('subagent_compaction_marks_lrs.py', 'subagent_compaction_marks_ssc.py')]),
    'extract_handback_ssc.py': ('extract_handback_lrs.py', 'extract_handback_ssc.py',
                                [('extract_handback_lrs.py', 'extract_handback_ssc.py')]),
    'signatures_vs_targets_ssc.py': ('signatures_vs_targets_lrs.py', 'signatures_vs_targets_ssc.py',
                                     [('Orchestrator (lrs, lower-row separation)', 'Orchestrator (ssc, the south support side)'),
                                      ('signatures_vs_targets_lrs.py', 'signatures_vs_targets_ssc.py'), (NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'pp_compare_ssc.py': ('pp_compare_lrs.py', 'pp_compare_ssc.py',
                          [('Orchestrator (lrs, lower-row separation)', 'Orchestrator (ssc, the south support side)'),
                           (NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'quote_check_brief.py': ('quote_check_brief.py', 'quote_check_brief.py', [('Orchestrator (lrs)', 'Orchestrator (ssc)')]),
    'privacy_counts_ssc.py': ('privacy_counts_lrs.py', 'privacy_counts_ssc.py',
                              [('privacy_counts_lrs.py', 'privacy_counts_ssc.py'),
                               ("OWN = ('TurmiteLean/Highways/PlateauLowerRowSeparation', 'docs/m2_lower_row_separation_equality_case', 'scripts/plateau_lower_row_separation')",
                                "OWN = ('TurmiteLean/Highways/PlateauSouthSupportSide', 'docs/m2_south_support_side_shared_base_curve', 'scripts/plateau_south_support_side')"),
                               ("'baseline_lrs/untracked.sha256'", "'baseline_ssc/untracked.sha256'"),
                               ("'review_lrs/agent_id.txt'", "'review_ssc/agent_id.txt'")]),
}
P1 = ['check.sh', 'find_send_stamp.py', 'make_audits_file.sh', 'audit_phase.py', 'multi_call_messages.py', 'relative_paths.py',
      'paths_touched.py', 'my_calls_since.py', 'calls_in_window.py', 'extract_sent.py', 'handback_sentences.py',
      'error_results_ssc.py', 'subagent_compaction_marks_ssc.py', 'extract_handback_ssc.py', 'signatures_vs_targets_ssc.py',
      'pp_compare_ssc.py', 'quote_check_brief.py', 'privacy_counts_ssc.py']
LEFT = re.compile(r'lrs|trf|sbc|rgc|psf|487ffcd1|d1a25f27|7a95453d|0b4e7273|lower_row_separation_equality|lower-row-separation-equality|'
                  r'9,?510|8,?797|\b112\b|\b108\b|8d37eba1|6912325395|MARK_before_launch|singlePass_support_side|'
                  r'topRight_cell_not_connected_lower_support')
names = sys.argv[1:]
if names == ['all-p1']:
    names = P1
for name in names:
    src, new, reps = JOBS[name]
    t = (SRC / src).read_text(encoding='utf-8')
    n = 0
    for old, rep in reps:
        k = t.count(old)
        assert k >= 1, (name, old[:70])
        n += k
        t = t.replace(old, rep)
    out = DST / new
    assert not out.exists(), out
    out.write_text(t, encoding='utf-8')
    left = sorted(set(LEFT.findall(t)))
    print('%-34s <- %-34s replacements applied %2d | lines %3d | left-over old constants: %s' % (new, src, n, t.count('\n'), left))
    for i, line in enumerate(t.split('\n'), 1):
        if LEFT.search(line):
            print('      line %d: %s' % (i, line.strip()[:200]))
