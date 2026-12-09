#!/usr/bin/env python3
"""Orchestrator (fcv): copy tools of the previous Lean round (review_ssc) into review_fcv with exact textual
replacements; every replacement must occur (asserted); afterwards each tool is listed with its left-over constants
of an old round. Refuses to overwrite. Text only.
usage: python3 -I adapt_tools_fcv.py <job> [<job> ...]      (job names: the keys of JOBS; 'all-p1' = the Phase 1 set)"""
import pathlib, re, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_ssc'
DST = SP / 'review_fcv'
BASE_OLD = '1084a422924579ab3e9b03bb0c242cd0d50d0721'
BASE_NEW = '91357a8bafa38c51d3ad9a3112c0713e6395fc02'
NEW_OK_OLD = ("NEW_OK='^(docs/m2_south_support_side_shared_base_curve_instruction_verbatim\\.md|docs/m2_south_support_side_shared_base_curve_report\\.md|"
              "docs/m2_south_support_side_shared_base_curve_evidence/.*|TurmiteLean/Highways/PlateauSouthSupportSide/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_south_support_side/[A-Za-z0-9_.]+)$'")
NEW_OK_NEW = ("NEW_OK='^(docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim\\.md|docs/m2_first_contact_visit_count_shortest_gap_sharing_report\\.md|"
              "docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/.*|TurmiteLean/Highways/PlateauFirstContactVisitCount/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_first_contact_visit_count/[A-Za-z0-9_.]+)$'")
LRS_LINE = ('echo "== files under TurmiteLean/Highways/PlateauLowerRowSeparation now (expect the one of the baseline): '
            '$(ls "$REPO/TurmiteLean/Highways/PlateauLowerRowSeparation" | tr \'\\n\' \' \')=="')
CHECK = [
    ('the south support side of c* and a shared base curve at v = u + rho + 2 (ssc)',
     'first-contact visit counts and sharing at v = u + rho + 3 (fcv)'),
    ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
    ('RP=$SP/review_ssc', 'RP=$SP/review_fcv'), ('BL=$SP/baseline_ssc', 'BL=$SP/baseline_fcv'),
    ('BR=lean/m2-south-support-side-shared-base-curve-2026-12-06', 'BR=lean/m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09'),
    ('REC=docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md',
     'REC=docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md'),
    ('KC=scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh',
     'KC=scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh\n'
     'KD=scripts/plateau_south_support_side/verify_plateau_south_support_side.sh'),
    ('COMM=$RP/commission_ssc_source_copy.txt', 'COMM=$RP/commission_fcv_source_copy.txt'),
    (NEW_OK_OLD, NEW_OK_NEW),
    ('(placed: 73 / 13740 / b771be742916f7dd9bdb512bec77cbcb2bdde769d637e3b68d2f7c87438ce2a4',
     '(placed: 52 / 13314 / c2f6924e893279225015cf38730f988fd3e41d20e6b8facb659822a03f4ba46f'),
    (LRS_LINE,
     LRS_LINE + '\n'
     'echo "== files under scripts/plateau_south_support_side now (expect the five of the baseline): '
     '$(ls "$REPO/scripts/plateau_south_support_side" | tr \'\\n\' \' \')=="\n'
     'echo "== files under TurmiteLean/Highways/PlateauSouthSupportSide now (expect the two of the baseline): '
     '$(ls "$REPO/TurmiteLean/Highways/PlateauSouthSupportSide" | tr \'\\n\' \' \')=="'),
    ('for f in "$VER" "$KA" "$KB" "$KC"; do', 'for f in "$VER" "$KA" "$KB" "$KC" "$KD"; do'),
    ('all 9982 baseline tracked files', 'all 10510 baseline tracked files'),
    ('archives: 113 directories, 9261 tracked files', 'archives: 114 directories, 9778 tracked files'),
    ('under the 113 archive directories', 'under the 114 archive directories'),
    ('tracked count now (baseline 9982)', 'tracked count now (baseline 10510)'),
    ('branches (expect 109)', 'branches (expect 111)'),
    ('(expect ca31e779...7369)', '(expect 4fe85fa9...7141)'),
]
NAMES_OLD = "NAMES = ('topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')"
NAMES_NEW = ("NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four', "
             "'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three', "
             "'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ', "
             "'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')")
NS_OLD = "NS = 'TurmiteLean.Highways.PlateauSouthSupportSide.'"
NS_NEW = "NS = 'TurmiteLean.Highways.PlateauFirstContactVisitCount.'"
TITLE = ('Orchestrator (ssc, the south support side)', 'Orchestrator (fcv, first-contact visit counts)')
JOBS = {
    'check.sh': ('check.sh', 'check.sh', CHECK),
    'find_send_stamp.py': ('find_send_stamp.py', 'find_send_stamp.py', []),
    'make_audits_file.sh': ('make_audits_file.sh', 'make_audits_file.sh', []),
    'audit_phase.py': ('audit_phase.py', 'audit_phase.py', [('SP/ssc/', 'SP/fcv/')]),
    'multi_call_messages.py': ('multi_call_messages.py', 'multi_call_messages.py', []),
    'relative_paths.py': ('relative_paths.py', 'relative_paths.py', []),
    'relative_paths_all_rows.py': ('relative_paths_all_rows.py', 'relative_paths_all_rows.py', []),
    'paths_touched.py': ('paths_touched.py', 'paths_touched.py', []),
    'my_calls_since.py': ('my_calls_since.py', 'my_calls_since.py', [('Orchestrator (ssc)', 'Orchestrator (fcv)')]),
    'calls_in_window.py': ('calls_in_window.py', 'calls_in_window.py', []),
    'extract_sent.py': ('extract_sent.py', 'extract_sent.py', []),
    'handback_sentences.py': ('handback_sentences.py', 'handback_sentences.py', []),
    'error_results_fcv.py': ('error_results_ssc.py', 'error_results_fcv.py', [('error_results_ssc.py', 'error_results_fcv.py')]),
    'subagent_compaction_marks_fcv.py': ('subagent_compaction_marks_ssc.py', 'subagent_compaction_marks_fcv.py',
                                         [('subagent_compaction_marks_ssc.py', 'subagent_compaction_marks_fcv.py')]),
    'extract_handback_fcv.py': ('extract_handback_ssc.py', 'extract_handback_fcv.py',
                                [('extract_handback_ssc.py', 'extract_handback_fcv.py')]),
    'signatures_vs_targets_fcv.py': ('signatures_vs_targets_ssc.py', 'signatures_vs_targets_fcv.py',
                                     [TITLE, ('signatures_vs_targets_ssc.py', 'signatures_vs_targets_fcv.py'), (NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'pp_compare_fcv.py': ('pp_compare_ssc.py', 'pp_compare_fcv.py', [TITLE, (NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'quote_check_brief.py': ('quote_check_brief.py', 'quote_check_brief.py', [('Orchestrator (ssc)', 'Orchestrator (fcv)')]),
    'privacy_counts_fcv.py': ('privacy_counts_ssc.py', 'privacy_counts_fcv.py',
                              [('privacy_counts_ssc.py', 'privacy_counts_fcv.py'),
                               ("OWN = ('TurmiteLean/Highways/PlateauSouthSupportSide', 'docs/m2_south_support_side_shared_base_curve', 'scripts/plateau_south_support_side')",
                                "OWN = ('TurmiteLean/Highways/PlateauFirstContactVisitCount', 'docs/m2_first_contact_visit_count_shortest_gap_sharing', 'scripts/plateau_first_contact_visit_count')"),
                               ("'baseline_ssc/untracked.sha256'", "'baseline_fcv/untracked.sha256'"),
                               ("'review_ssc/agent_id.txt'", "'review_fcv/agent_id.txt'")]),
}
P1 = ['check.sh', 'find_send_stamp.py', 'make_audits_file.sh', 'audit_phase.py', 'multi_call_messages.py', 'relative_paths.py',
      'relative_paths_all_rows.py', 'paths_touched.py', 'my_calls_since.py', 'calls_in_window.py', 'extract_sent.py',
      'handback_sentences.py', 'error_results_fcv.py', 'subagent_compaction_marks_fcv.py', 'extract_handback_fcv.py',
      'signatures_vs_targets_fcv.py', 'pp_compare_fcv.py', 'quote_check_brief.py', 'privacy_counts_fcv.py']
LEFT = re.compile(r'ssc|lrs|trf|sbc|lgc|rgc|psf|1084a422|487ffcd1|45687bc3|south_support_side_shared|south-support-side-shared|'
                  r'9,?982|9,?261|10,?508|\b113\b|\b109\b|ca31e779|b771be74|13740|topRight_cell_south_support_side|'
                  r'topRight_cell_shared_base_curve|2026-12-0[1-8]')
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
