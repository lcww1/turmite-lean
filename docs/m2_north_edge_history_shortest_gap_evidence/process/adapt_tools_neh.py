#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): copy tools of the previous Lean
round (review_agv) into review_neh with textual replacements; afterwards each tool is listed with its left-over
constants of the old round, for a reading by hand. Refuses to overwrite. Text only.
In every tool: the token agv becomes neh; a docstring or comment head `Orchestrator (<old subject>)` becomes
`Orchestrator (neh, the north-edge history criterion at the shortest strict gap)`; the old round's own stems become
this round's; then the job's own replacements, each of which must occur.
usage: python3 -I adapt_tools_neh.py <job> [<job> ...]     (a job is a key of JOBS, or 'generic:<old name>' for a tool
that needs only the common replacements; its new name is the old one with agv replaced by neh)"""
import pathlib, re, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_agv'
DST = SP / 'review_neh'
BASE_OLD = '0a9680affec2892970485187bed6015164346875'
BASE_NEW = '0145710df90a1a7da935e727d1d2a663ade05bcd'
TOKEN = re.compile(r'(?<![A-Za-z0-9])agv(?![A-Za-z0-9])')
HEAD = re.compile(r'Orchestrator \((?!neh, the north-edge)[^)\n]*\)')
SUBJECT = 'Orchestrator (neh, the north-edge history criterion at the shortest strict gap)'
COMMON = [
    ('m2_all_gap_visit_criterion_next_lap_sharing', 'm2_north_edge_history_shortest_gap'),
    ('m2-all-gap-visit-criterion-next-lap-sharing-2026-12-09', 'm2-north-edge-history-shortest-gap-2026-12-10'),
]
FCV = ('echo "== files under TurmiteLean/Highways/PlateauFirstContactVisitCount now (expect the two of the baseline): '
       '$(ls "$REPO/TurmiteLean/Highways/PlateauFirstContactVisitCount" | tr \'\\n\' \' \')=="')
CHECK = [
    ('# Orchestrator state check for the commission: the all-gap visit criterion and public next-lap sharing (neh).',
     '# Orchestrator state check for the commission: the north-edge history criterion at the shortest strict gap (neh).'),
    ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
    ('TurmiteLean/Highways/PlateauAllGapSharing/[A-Za-z0-9_]+', 'TurmiteLean/Highways/PlateauNorthEdgeHistory/[A-Za-z0-9_]+'),
    ('scripts/plateau_all_gap_sharing/[A-Za-z0-9_.]+', 'scripts/plateau_north_edge_history/[A-Za-z0-9_.]+'),
    ('KE=scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh',
     'KE=scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh\n'
     'KF=scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh'),
    ('(placed: 67 / 13281 / 2a28fb320f321f36458192ac89a617f0e9ed9137caf19166cda6a8986e573ee8',
     '(placed: 67 / 16557 / 758c94ecb60be0fc3c9ab29ec48bb3d37bea03367e9bb4f99713f9a81915c03e'),
    (FCV,
     FCV + '\n'
     'echo "== files under scripts/plateau_all_gap_sharing now (expect the five of the baseline): '
     '$(ls "$REPO/scripts/plateau_all_gap_sharing" | tr \'\\n\' \' \')=="\n'
     'echo "== files under TurmiteLean/Highways/PlateauAllGapSharing now (expect the two of the baseline): '
     '$(ls "$REPO/TurmiteLean/Highways/PlateauAllGapSharing" | tr \'\\n\' \' \')=="'),
    ('for f in "$VER" "$KA" "$KB" "$KC" "$KD" "$KE"; do', 'for f in "$VER" "$KA" "$KB" "$KC" "$KD" "$KE" "$KF"; do'),
    ('all 11095 baseline tracked files', 'all 11732 baseline tracked files'),
    ('archives: 115 directories, 10354 tracked files', 'archives: 116 directories, 10980 tracked files'),
    ('under the 115 archive directories', 'under the 116 archive directories'),
    ('tracked count now (baseline 11095)', 'tracked count now (baseline 11732)'),
    ('branches (expect 112)', 'branches (expect 114)'),
    ('(expect 2a78d437...51dd)', '(expect f7b1a908...1319)'),
    ('remote refs containing the commit (expect 0: nothing pushed)',
     'remote refs containing the commit (expect 0: nothing of this milestone pushed)'),
    ('echo "remote refs containing HEAD: $(G branch -r --contains HEAD 2>/dev/null | wc -l | tr -d \' \')"',
     'echo "remote refs containing HEAD (pre: 1, the baseline was pushed on 2026-12-10; after the commit: 0): '
     '$(G branch -r --contains HEAD 2>/dev/null | wc -l | tr -d \' \')"'),
]
NAMES_OLD = "NAMES = ('topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')"
NAMES_NEW = ("NAMES = ('topRight_cell_even_and_south_history_eq_north_history', "
             "'topRight_cell_visit_iff_north_history_odd_of_gap_three')")
NS_OLD = "NS = 'TurmiteLean.Highways.PlateauAllGapSharing.'"
NS_NEW = "NS = 'TurmiteLean.Highways.PlateauNorthEdgeHistory.'"
OWN_OLD = "OWN = ('TurmiteLean/Highways/PlateauAllGapSharing', 'docs/m2_north_edge_history_shortest_gap', 'scripts/plateau_all_gap_sharing')"
OWN_NEW = "OWN = ('TurmiteLean/Highways/PlateauNorthEdgeHistory', 'docs/m2_north_edge_history_shortest_gap', 'scripts/plateau_north_edge_history')"
# job -> (source name, new name, replacements applied AFTER the common ones; each must occur)
JOBS = {
    'check.sh': ('check.sh', 'check.sh', CHECK),
    'signatures_vs_targets_neh.py': ('signatures_vs_targets_agv.py', 'signatures_vs_targets_neh.py', [(NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'pp_compare_neh.py': ('pp_compare_agv.py', 'pp_compare_neh.py', [(NAMES_OLD, NAMES_NEW), (NS_OLD, NS_NEW)]),
    'privacy_counts_neh.py': ('privacy_counts_agv.py', 'privacy_counts_neh.py', [(OWN_OLD, OWN_NEW)]),
    'make_checkout_neh.sh': ('make_checkout_agv.sh', 'make_checkout_neh.sh', [
        ('BASE=' + BASE_OLD, 'BASE=' + BASE_NEW),
        ('MOD=TurmiteLean/Highways/PlateauAllGapSharing', 'MOD=TurmiteLean/Highways/PlateauNorthEdgeHistory'),
        ('DRV=scripts/plateau_all_gap_sharing', 'DRV=scripts/plateau_north_edge_history'),
        ("= 11095", "= 11732"),
        ('m2_all_gap_sharing_parity_outputs', 'm2_north_edge_history_parity_outputs'),
        ("that hold all_gap: $(ls $CK/docs | /usr/bin/grep -i -c 'all_gap')",
         "that hold north_edge: $(ls $CK/docs | /usr/bin/grep -i -c 'north_edge')"),
    ]),
}
LEFT = re.compile(r'agv|0a9680af|91357a8b|de9e66fe|all_gap_visit|all-gap-visit|all-gap|next-lap|next_lap|'
                  r'PlateauAllGapSharing|plateau_all_gap_sharing|11,?095|10,?354|(?<![0-9a-f])115(?![0-9a-f])|'
                  r'(?<![0-9a-f])112(?![0-9a-f])|2a78d437|2a28fb32|13281|topRight_cell_shares|VisitCriterion|'
                  r'NextLapSharing|(?<![0-9a-f])830(?![0-9a-f])|2026-12-0[1-9]|first.contact|lower-row|top-right footprint|'
                  r'south support|(?<![0-9a-f])39(?![0-9a-f])|\bsix\b|\bfive\b|\beight\b')
for job in sys.argv[1:]:
    if job.startswith('generic:'):
        src = job.split(':', 1)[1]
        new, reps = TOKEN.sub('neh', src), []
    else:
        src, new, reps = JOBS[job]
    t = (SRC / src).read_text(encoding='utf-8')
    n = len(TOKEN.findall(t))
    t = TOKEN.sub('neh', t)
    k = len(HEAD.findall(t))
    t = HEAD.sub(SUBJECT, t)
    n += k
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
