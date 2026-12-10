#!/usr/bin/env python3
"""Orchestrator (agv, the all-gap visit criterion and public next-lap sharing): copy tools of the previous Lean round
(review_fcv) into review_agv with textual replacements; afterwards each tool is listed with its left-over constants
of the old round, for a reading by hand. Refuses to overwrite. Text only.
usage: python3 -I adapt_tools_agv.py <job> [<job> ...]     (a job is a key of JOBS, or 'generic:<old name>' for a tool
that needs only the common replacements; its new name is the old one with fcv replaced by agv)"""
import pathlib, re, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_fcv'
DST = SP / 'review_agv'
BASE_OLD = '91357a8bafa38c51d3ad9a3112c0713e6395fc02'
BASE_NEW = '0a9680affec2892970485187bed6015164346875'
TOKEN = re.compile(r'(?<![A-Za-z0-9])fcv(?![A-Za-z0-9])')
COMMON = [
    ('m2_first_contact_visit_count_shortest_gap_sharing', 'm2_all_gap_visit_criterion_next_lap_sharing'),
    ('m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09', 'm2-all-gap-visit-criterion-next-lap-sharing-2026-12-09'),
]
SSS = ('echo "== files under TurmiteLean/Highways/PlateauSouthSupportSide now (expect the two of the baseline): '
       '$(ls "$REPO/TurmiteLean/Highways/PlateauSouthSupportSide" | tr \'\\n\' \' \')=="')
CHECK = [
    ('first-contact visit counts and sharing at v = u + rho + 3 (agv)',
     'the all-gap visit criterion and public next-lap sharing (agv)'),
    ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
    ('TurmiteLean/Highways/PlateauFirstContactVisitCount/[A-Za-z0-9_]+', 'TurmiteLean/Highways/PlateauAllGapSharing/[A-Za-z0-9_]+'),
    ('scripts/plateau_first_contact_visit_count/[A-Za-z0-9_.]+', 'scripts/plateau_all_gap_sharing/[A-Za-z0-9_.]+'),
    ('KD=scripts/plateau_south_support_side/verify_plateau_south_support_side.sh',
     'KD=scripts/plateau_south_support_side/verify_plateau_south_support_side.sh\n'
     'KE=scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh'),
    ('(placed: 52 / 13314 / c2f6924e893279225015cf38730f988fd3e41d20e6b8facb659822a03f4ba46f',
     '(placed: 67 / 13281 / 2a28fb320f321f36458192ac89a617f0e9ed9137caf19166cda6a8986e573ee8'),
    (SSS,
     SSS + '\n'
     'echo "== files under scripts/plateau_first_contact_visit_count now (expect the five of the baseline): '
     '$(ls "$REPO/scripts/plateau_first_contact_visit_count" | tr \'\\n\' \' \')=="\n'
     'echo "== files under TurmiteLean/Highways/PlateauFirstContactVisitCount now (expect the two of the baseline): '
     '$(ls "$REPO/TurmiteLean/Highways/PlateauFirstContactVisitCount" | tr \'\\n\' \' \')=="'),
    ('for f in "$VER" "$KA" "$KB" "$KC" "$KD"; do', 'for f in "$VER" "$KA" "$KB" "$KC" "$KD" "$KE"; do'),
    ('all 10510 baseline tracked files', 'all 11095 baseline tracked files'),
    ('archives: 114 directories, 9778 tracked files', 'archives: 115 directories, 10354 tracked files'),
    ('under the 114 archive directories', 'under the 115 archive directories'),
    ('tracked count now (baseline 10510)', 'tracked count now (baseline 11095)'),
    ('branches (expect 111)', 'branches (expect 112)'),
    ('(expect 4fe85fa9...7141)', '(expect 2a78d437...51dd)'),
]
NAMES_OLD = ("NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four', "
             "'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three', "
             "'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ', "
             "'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')")
NAMES_NEW = "NAMES = ('topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')"
NS_OLD = "NS = 'TurmiteLean.Highways.PlateauFirstContactVisitCount.'"
NS_NEW = "NS = 'TurmiteLean.Highways.PlateauAllGapSharing.'"
OWN_OLD = "OWN = ('TurmiteLean/Highways/PlateauFirstContactVisitCount', 'docs/m2_all_gap_visit_criterion_next_lap_sharing', 'scripts/plateau_first_contact_visit_count')"
OWN_NEW = "OWN = ('TurmiteLean/Highways/PlateauAllGapSharing', 'docs/m2_all_gap_visit_criterion_next_lap_sharing', 'scripts/plateau_all_gap_sharing')"
# job -> (source name, new name, replacements applied AFTER the common ones; each must occur)
JOBS = {
    'check.sh': ('check.sh', 'check.sh', CHECK),
    'signatures_vs_targets_agv.py': ('signatures_vs_targets_fcv.py', 'signatures_vs_targets_agv.py', [(NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'pp_compare_agv.py': ('pp_compare_fcv.py', 'pp_compare_agv.py', [(NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'privacy_counts_agv.py': ('privacy_counts_fcv.py', 'privacy_counts_agv.py', [(OWN_OLD, OWN_NEW)]),
}
LEFT = re.compile(r'fcv|91357a8b|45687bc3|1084a422|first_contact_visit_count_shortest|first-contact-visit-count|'
                  r'PlateauFirstContactVisitCount|plateau_first_contact_visit_count|10,?510|9,?778|\b114\b|\b111\b|'
                  r'4fe85fa9|c2f6924e|13314|firstContact_|topRight_cell_(?:shares_iff_onGamma|not_shares|onGamma)|'
                  r'VisitCount|ShortestGap|\b826\b|2026-12-0[1-8]')
for job in sys.argv[1:]:
    if job.startswith('generic:'):
        src = job.split(':', 1)[1]
        new, reps = TOKEN.sub('agv', src), []
    else:
        src, new, reps = JOBS[job]
    t = (SRC / src).read_text(encoding='utf-8')
    n = len(TOKEN.findall(t))
    t = TOKEN.sub('agv', t)
    for old, rep in COMMON:
        n += t.count(old)
        t = t.replace(old, rep)
    for old, rep in reps:
        k = t.count(old)
        assert k >= 1, (job, old[:80])
        n += k
        t = t.replace(old, rep)
    out = DST / new
    assert not out.exists(), out
    out.write_text(t, encoding='utf-8')
    left = sorted(set(LEFT.findall(t)))
    print('%-36s <- %-36s replacements %3d | lines %4d | left-over old constants: %s' % (new, src, n, t.count('\n'), left))
    for i, line in enumerate(t.split('\n'), 1):
        if LEFT.search(line):
            print('      line %d: %s' % (i, line.strip()[:210]))
