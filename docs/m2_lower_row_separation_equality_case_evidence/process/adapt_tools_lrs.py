#!/usr/bin/env python3
"""Orchestrator (lrs): copy tools of the two previous rounds (review_trf, review_sbc) into review_lrs with exact
textual replacements; every replacement must occur (asserted); afterwards each tool is listed with its left-over
constants of an old round. Refuses to overwrite. Text only.
usage: python3 -I adapt_tools_lrs.py <job> [<job> ...]      (job names: the keys of JOBS; 'all-p1' = the Phase 1 set)"""
import pathlib, re, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
DST = SP / 'review_lrs'
BASE_OLD = 'd1a25f270b56f988d84e54ae7ff584ecab3006e4'
BASE_NEW = '487ffcd11f38bab625d25d65bd7c666d5d6701fd'
NEW_OK_OLD = ("NEW_OK='^(docs/m2_top_right_cell_first_contact_instruction_verbatim\\.md|docs/m2_top_right_cell_first_contact_report\\.md|"
              "docs/m2_top_right_cell_first_contact_evidence/.*|TurmiteLean/Highways/PlateauTopRightCell/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_top_right_cell/[A-Za-z0-9_.]+)$'")
NEW_OK_NEW = ("NEW_OK='^(docs/m2_lower_row_separation_equality_case_instruction_verbatim\\.md|docs/m2_lower_row_separation_equality_case_report\\.md|"
              "docs/m2_lower_row_separation_equality_case_evidence/.*|TurmiteLean/Highways/PlateauLowerRowSeparation/[A-Za-z0-9_]+\\.lean|"
              "scripts/plateau_lower_row_separation/[A-Za-z0-9_.]+)$'")
CHECK = [
    ('the top-right footprint cell differs from every first-contact cell (trf)', 'lower-row separation and the equality case v = u + rho + 2 (lrs)'),
    ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
    ('RP=$SP/review_trf', 'RP=$SP/review_lrs'), ('BL=$SP/baseline_trf', 'BL=$SP/baseline_lrs'),
    ('BR=lean/m2-top-right-cell-first-contact-2026-12-05', 'BR=lean/m2-lower-row-separation-equality-case-2026-12-06'),
    ('REC=docs/m2_top_right_cell_first_contact_instruction_verbatim.md', 'REC=docs/m2_lower_row_separation_equality_case_instruction_verbatim.md'),
    ('KA=scripts/plateau_slide_failure/verify_plateau_slide_failure.sh',
     'KA=scripts/plateau_slide_failure/verify_plateau_slide_failure.sh\nKB=scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh'),
    ('COMM=$RP/commission_trf_source_copy.txt', 'COMM=$RP/commission_lrs_source_copy.txt'),
    ('MARK=$RP/MARK_before_agent', 'MARK=$RP/MARK_before_launch'),
    (NEW_OK_OLD, NEW_OK_NEW),
    ('(placed: 61 / 13402 / 2de459', '(placed: 62 / 12447 / 6912325395e2c439d632f73900a5f85367447f6b80adf1f8b5818ebcf78b4e03; the previous round\'s line read 2de459'),
    ('echo "== files under scripts/plateau_slide_failure now (expect the five of the baseline): $(ls "$REPO/scripts/plateau_slide_failure" | tr \'\\n\' \' \')=="',
     'echo "== files under scripts/plateau_slide_failure now (expect the five of the baseline): $(ls "$REPO/scripts/plateau_slide_failure" | tr \'\\n\' \' \')=="\n'
     'echo "== files under scripts/plateau_top_right_cell now (expect the five of the baseline): $(ls "$REPO/scripts/plateau_top_right_cell" | tr \'\\n\' \' \')=="\n'
     'echo "== files under TurmiteLean/Highways/PlateauTopRightCell now (expect the one of the baseline): $(ls "$REPO/TurmiteLean/Highways/PlateauTopRightCell" | tr \'\\n\' \' \')=="'),
    ('for f in "$VER" "$KA"; do', 'for f in "$VER" "$KA" "$KB"; do'),
    ('all 9077 baseline tracked files', 'all 9510 baseline tracked files'),
    ('archives: 111 directories, 8374 tracked files', 'archives: 112 directories, 8797 tracked files'),
    ('under the 111 archive directories', 'under the 112 archive directories'),
    ('tracked count now (baseline 9077)', 'tracked count now (baseline 9510)'),
    ('branches (expect 106)', 'branches (expect 108)'),
    ('(expect cc986fc0...5ab8)', '(expect 8d37eba1...0bdd)'),
]
JOBS = {
    'check.sh': ('review_trf/check.sh', 'check.sh', CHECK),
    'find_send_stamp.py': ('review_sbc/find_send_stamp.py', 'find_send_stamp.py', []),
    'make_audits_file.sh': ('review_sbc/make_audits_file.sh', 'make_audits_file.sh', []),
    'audit_phase.py': ('review_sbc/audit_phase.py', 'audit_phase.py', [("SP/sbc/", "SP/lrs/")]),
    'multi_call_messages.py': ('review_sbc/multi_call_messages.py', 'multi_call_messages.py', []),
    'relative_paths.py': ('review_sbc/relative_paths.py', 'relative_paths.py', []),
    'paths_touched.py': ('review_sbc/paths_touched.py', 'paths_touched.py', []),
    'where_decl.py': ('review_trf/where_decl.py', 'where_decl.py', []),
    'my_calls_since.py': ('review_sbc/my_calls_since.py', 'my_calls_since.py', [('Orchestrator (sbc)', 'Orchestrator (lrs)')]),
    'calls_in_window.py': ('review_sbc/calls_in_window.py', 'calls_in_window.py', []),
    'extract_sent.py': ('review_sbc/extract_sent.py', 'extract_sent.py', []),
    'handback_sentences.py': ('review_sbc/handback_sentences.py', 'handback_sentences.py', []),
}
P1 = ['check.sh', 'find_send_stamp.py', 'make_audits_file.sh', 'audit_phase.py', 'multi_call_messages.py', 'relative_paths.py',
      'paths_touched.py', 'where_decl.py', 'my_calls_since.py', 'calls_in_window.py', 'extract_sent.py', 'handback_sentences.py']
LEFT = re.compile(r'trf|sbc|rgc|psf|d1a25f27|7a95453d|0b4e7273|top_right_cell_first_contact|top-right-cell|shared_base_curve|'
                  r'9,?077|8,?374|\b111\b|\b106\b|\b107\b|cc986fc0|bc1946c7|MARK_before_agent|2026-12-0[1-5]')
names = sys.argv[1:]
if names == ['all-p1']:
    names = P1
for name in names:
    src, new, reps = JOBS[name]
    t = (SP / src).read_text(encoding='utf-8')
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
    print('%-24s <- %-36s replacements applied %2d | lines %3d | left-over old constants: %s' % (new, src, n, t.count('\n'), left))
    for i, line in enumerate(t.split('\n'), 1):
        if LEFT.search(line):
            print('      line %d: %s' % (i, line.strip()[:200]))
