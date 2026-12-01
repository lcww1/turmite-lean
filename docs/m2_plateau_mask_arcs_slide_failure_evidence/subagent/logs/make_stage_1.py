# make_stage_1.py -- prepare the subagent's staging tree for the evidence folder (Phase 4, Task B), in scratch only.
# It writes digest listings (in place of the development destinations and of the tampered control copies) under
# A/stage_work/, byte-copies every staged file to A/stage_1/place/<repository-relative path> (mode 644), and writes
# A/stage_map_1.tsv, A/stage_1/MANIFEST.txt and A/stage_1/left_out.txt. Every entry of A is either staged or listed
# as left out with a reason (checked exhaustively at the end). It reads and writes only under A and starts no process.
import hashlib
import os
import re
import shutil
import stat

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
EV = 'docs/m2_plateau_mask_arcs_slide_failure_evidence'
SUB = EV + '/subagent'
WORK = A + '/stage_work'
STAGE = A + '/stage_1'
PLACE = STAGE + '/place'


def sha(path):
    with open(path, 'rb') as handle:
        return hashlib.sha256(handle.read()).hexdigest()


def listing(roots, out_path, title):
    lines = [title, 'columns: relative path | type | size | sha256 (files) or link target (links)']
    for root in roots:
        base = os.path.basename(root)
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames.sort()
            for name in sorted(dirnames + filenames):
                path = os.path.join(dirpath, name)
                rel = base + '/' + os.path.relpath(path, root)
                if os.path.islink(path):
                    lines.append('%s | link | - | %s' % (rel, os.readlink(path).replace(A, 'A')))
                elif os.path.isdir(path):
                    lines.append('%s | dir | - | -' % rel)
                else:
                    lines.append('%s | file | %d | %s' % (rel, os.path.getsize(path), sha(path)))
    with open(out_path, 'w', encoding='utf-8') as handle:
        handle.write('\n'.join(lines) + '\n')


os.makedirs(WORK, exist_ok=False)
os.makedirs(PLACE, exist_ok=False)
listing([A + '/dev_evidence_1', A + '/dev_evidence_2', A + '/dev_evidence_3'], WORK + '/dev_evidence_digests.txt',
        'Digest listing of the three development destinations (their files are not staged; the run of record, '
        'focused/, holds the same bytes)')
for k, folder in ((1, 'controls'), (2, 'controls_2'), (3, 'controls_3')):
    listing([A + '/' + folder], WORK + '/controls_round%d_digests.txt' % k,
            'Digest listing of A/%s (control round %d): the tampered copies, the per-control outputs (*.out), the C14 '
            'destination and the scratch links are listed here instead of staged' % (folder, k))

M = []  # (repository-relative destination, scratch source)


def add(dest, src):
    M.append((dest, src))


add(EV + '/verify_parity_output.txt', A + '/verify_parity_run.txt')
add(EV + '/focused_verify_output.txt', A + '/focused_record_run.txt')
for name in ('clock.txt', 'conduct.txt', 'failures.txt', 'steps_log.txt'):
    add(SUB + '/logs/' + name, A + '/' + name)
for name in ('preflight.txt', 'status_step0.txt', 'lean_version.txt', 'search_named.py', 'search1.txt', 'search2.txt',
             'search3.txt', 'commission_vs_record.txt', 'dev_MaskArcs_1.txt', 'dev_SlideFailure_1.txt',
             'build_MaskArcs_run1.txt', 'build_MaskArcs_run2.txt', 'build_MaskArcs.txt', 'build_SlideFailure_run1.txt',
             'build_SlideFailure.txt', 'lean_MaskArcs.txt', 'lean_SlideFailure.txt', 'gen_conform.py',
             'conform_out.txt'):
    add(SUB + '/phase1/' + name, A + '/' + name)
add(SUB + '/phase1/conform.lean.txt', A + '/conform.lean')
D = SUB + '/driver_development/'
for name in ('p2_preflight.txt', 'p2_status_step0.txt', 'probe_theorem_statements_1.txt', 'dev_run_1.txt',
             'inventory_list.py', 'inventory_phase2.txt', 'listing.py', 'lake_build.txt', 'p2_status_step6.txt',
             'p2_tracked_check.txt', 'p2b_preflight.txt', 'p2b_status_step0.txt', 'p2b_diff_check_outputs.txt',
             'p2b_diff_shell.txt', 'dev_run_2.txt', 'p2b_status_step4.txt', 'p2b_tracked_check.txt',
             'p2c_preflight.txt', 'p2c_status_step0.txt', 'p2c_diff_check_outputs.txt', 'dev_run_3.txt',
             'p2c_status_step4.txt', 'p2c_tracked_check.txt'):
    add(D + name, A + '/' + name)
add(D + 'dev_evidence_digests.txt', WORK + '/dev_evidence_digests.txt')
add(D + 'phase2_versions/check_outputs.py', A + '/phase2_versions/check_outputs.py')
add(D + 'phase2_versions/verify_plateau_slide_failure.sh', A + '/phase2_versions/verify_plateau_slide_failure.sh')
add(D + 'phase2b_versions/check_outputs.py', A + '/phase2b_versions/check_outputs.py')
C = SUB + '/controls/'
add(C + 'round1/make_controls.py', A + '/make_controls.py')
add(C + 'round2/make_controls_2.py', A + '/make_controls_2.py')
add(C + 'round3/make_controls_3.py', A + '/make_controls_3.py')
add(C + 'round3/make_controls_3_out.txt', A + '/make_controls_3_out.txt')
for k, folder in ((1, 'controls'), (2, 'controls_2'), (3, 'controls_3')):
    for name in ('inputs.txt', 'results.txt', 'c14_run1.txt', 'C14_listing_before.txt', 'C14_listing_after.txt',
                 'C24_listing_before.txt', 'C24_listing_after.txt'):
        add(C + 'round%d/%s' % (k, name), A + '/' + folder + '/' + name)
    add(C + 'round%d/controls_round%d_digests.txt' % (k, k), WORK + '/controls_round%d_digests.txt' % k)
R = SUB + '/runs_of_record/'
for name in ('p3_preflight.txt', 'p3_status_step0.txt', 'p3_fresh_1.txt', 'p3_fresh_2.txt', 'p3_fresh_3.txt',
             'verify_parity_start.txt', 'verify_parity_exit.txt', 'p3_ev_listing.txt', 'p3_ev_names.txt',
             'p3_expected_names.txt', 'p3_fourteen.txt', 'p3_expected_names_2.txt', 'p3_fourteen_2.txt',
             'p3_run_vs_old.txt', 'compare_lines.py', 'p3_status_step4.txt', 'focused_record_start.txt',
             'focused_record_exit.txt', 'p3_focused_table.txt', 'p3_status_step7.txt', 'p3_tracked_check.txt',
             'p3_untracked_check.txt'):
    add(R + name, A + '/' + name)

# validations
dests = [d for d, _ in M]
assert len(dests) == len(set(dests)), 'duplicate destination'
component = re.compile(r'[A-Za-z0-9_.-]+')
problems = []
for dest, src in M:
    for part in dest.split('/'):
        if not component.fullmatch(part):
            problems.append('bad name component: ' + dest)
    if re.search(r'\.(lean|olean|ilean|ndjson)$', dest):
        problems.append('forbidden extension: ' + dest)
    if not os.path.isfile(src) or os.path.islink(src):
        problems.append('source missing or a link: ' + src)
    elif os.path.getsize(src) == 0:
        problems.append('empty source: ' + src)
assert not problems, problems

# copy, mode 644
manifest = []
total = 0
for dest, src in M:
    target = PLACE + '/' + dest
    os.makedirs(os.path.dirname(target), exist_ok=True)
    assert not os.path.exists(target), target
    shutil.copyfile(src, target)
    os.chmod(target, stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)
    size = os.path.getsize(target)
    digest = sha(target)
    assert digest == sha(src)
    total += size
    manifest.append('%s  %d  %s  %s' % (digest, size, dest, src.replace(A, 'A')))
with open(A + '/stage_map_1.tsv', 'w', encoding='utf-8') as handle:
    handle.write(''.join('%s\t%s\n' % (dest, src.replace(A, 'A')) for dest, src in M))
with open(STAGE + '/MANIFEST.txt', 'w', encoding='utf-8') as handle:
    handle.write('MANIFEST of A/stage_1/place (sha256, size in bytes, repository-relative path, scratch source)\n')
    handle.write('\n'.join(manifest) + '\n')

# left out, exhaustively over the top level of A
staged_sources = {src for _, src in M}
reasons = {
    'dev_evidence_1': 'development destination; its digests are in dev_evidence_digests.txt (same bytes as focused/)',
    'dev_evidence_2': 'development destination; its digests are in dev_evidence_digests.txt (same bytes as focused/)',
    'dev_evidence_3': 'development destination; its digests are in dev_evidence_digests.txt (same bytes as focused/)',
    'controls': 'round-1 control folder: tampered copies, per-control outputs, the C14 destination and a scratch link '
                'are listed in controls_round1_digests.txt; inputs.txt, results.txt and the C14/C24 files are staged',
    'controls_2': 'round-2 control folder: as round 1 (controls_round2_digests.txt)',
    'controls_3': 'round-3 control folder: as round 1 (controls_round3_digests.txt)',
    'phase2_versions': 'its two files are staged (driver_development/phase2_versions/)',
    'phase2b_versions': 'its file is staged (driver_development/phase2b_versions/)',
    'final': 'the text versions of the report: added in the placement phase (Phase 4 brief)',
    'final_work': 'Phase 4 working files (templates, build scripts, drafts, this script): added in the placement phase',
    'stage_1': 'this staging tree itself',
    'stage_work': 'the digest listings made by this script; each is staged under its own name',
    'stage_map_1.tsv': 'the map of this staging tree (Phase 4 output)',
    'p4_preflight.txt': 'a Phase 4 file: added in the placement phase',
    'p4_status_step0.txt': 'a Phase 4 file: added in the placement phase',
    'verify_parity_run.txt': 'staged as EV/verify_parity_output.txt',
    'focused_record_run.txt': 'staged as EV/focused_verify_output.txt',
}
left = []
unclassified = []
for name in sorted(os.listdir(A)):
    path = A + '/' + name
    if path in staged_sources and name not in reasons:
        continue
    if name in reasons:
        left.append('%s | %s' % (name, reasons[name]))
    else:
        unclassified.append(name)
with open(STAGE + '/left_out.txt', 'w', encoding='utf-8') as handle:
    handle.write('Entries of A not staged as themselves, and why (exhaustive over the top level of A; inside '
                 'the folders named here, the digest listings record every entry)\n')
    handle.write('\n'.join(left) + '\n')
    if unclassified:
        handle.write('UNCLASSIFIED: ' + ', '.join(unclassified) + '\n')
folders = sorted({os.path.dirname(d) for d in dests})
print('staged files:', len(M), 'total bytes:', total)
print('folders:', len(folders))
for f in folders:
    print('  ', f, sum(1 for d in dests if os.path.dirname(d) == f))
print('left out entries:', len(left), 'unclassified:', unclassified)
