"""make_last_stage.py -- Phase 6, step 5: the subagent's final map, its check, its staging tree, manifest and tree check.

Usage: python3 -I make_last_stage.py SP REPO SESSION_MANIFEST
1. Writes SP/vrc/last_map.tsv (<repository-relative path><TAB><source relative to SP>) and checks the map: every
   source exists, is a regular file and no link; no destination twice; no forbidden suffix (.lean, .olean, .ilean,
   .ndjson); no destination outside the report file and the evidence folder; no destination that exists in REPO or
   that the session's manifest holds; every evidence-folder path named in the two adapted regression READMEs exists
   in the planned folder (the thirteen outputs, the session's files and these), every backticked docs/ or scripts/
   path of theirs in REPO. The result goes to SP/vrc/last_map_check_out.txt (this file is part of the tree).
2. Only if the map check passed: builds SP/vrc/last_stage/place/<path> (files copied byte for byte, mode 644;
   directories 755) and SP/vrc/last_stage/MANIFEST.txt (<sha256>  <size>  <path>  <-  SP/<source>).
3. Checks the tree: every file against its manifest line and against its source; the manifest lists exactly the
   files; modes; no link; no forbidden suffix; nothing outside the two allowed places; no destination in REPO; no
   overlap with the session's manifest. The result goes to SP/vrc/last_stage_check_out.txt (not part of the tree).
Nothing existing is overwritten. Nothing is written under REPO.
"""
import hashlib, os, re, shutil, stat, sys
from collections import defaultdict

SP, REPO, SESSION_MANIFEST = sys.argv[1:4]
A = os.path.join(SP, 'vrc')
REPORT = 'docs/m2_verifier_repair_terminal_contact_report.md'
EVREL = 'docs/m2_verifier_repair_terminal_contact_evidence'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
THIRTEEN = ['toolchain.txt'] + [f'{p}{k}' for p in ('', 'highways_', 'plateau_', 'plateau_separation_',
                                                     'plateau_first_contact_', 'plateau_terminal_sliding_')
                                for k in ('kernel_axiom_audit.txt', 'theorem_statements.txt')]
OUT_MAP, OUT_MAPCHECK = os.path.join(A, 'last_map.tsv'), os.path.join(A, 'last_map_check_out.txt')
STAGE, OUT_TREECHECK = os.path.join(A, 'last_stage'), os.path.join(A, 'last_stage_check_out.txt')
for p in (OUT_MAP, OUT_MAPCHECK, STAGE, OUT_TREECHECK):
    if os.path.exists(p):
        sys.exit(f'refusing to overwrite {p}')

V = 'vrc'
ev = lambda rel: f'{EVREL}/{rel}'
MAP = [(REPORT, f'{V}/main_text_v3.md')]
MAP += [(ev(d), f'{V}/{s}') for d, s in (
    ('verify_parity_output.txt', 'production_run_output.txt'),
    ('verifier_diff.txt', 'verifier_diff_final.txt'),
    ('after_run_checks.py', 'after_run_checks.py'),
    ('after_run_checks_output.txt', 'after_run_checks_output.txt'),
    ('regression/guard_controls.py', 'regression_v2/guard_controls.py'),
    ('regression/compare_v1_v2.py', 'regression_v2/compare_v1_v2.py'),
    ('regression/private_audit_controls.py', 'regression_v2/private_audit_controls.py'),
    ('regression/README_regression.md', 'README_regression_ev_phase2.md'),
    ('regression/guard_controls_log.txt', 'regression_v2/guard_controls_log.txt'),
    ('regression/private_audit_controls_log.txt', 'regression_v2/private_audit_controls_log.txt'),
    ('regression/compare_v1_v2_log.txt', 'regression_v2/compare_v1_v2_log.txt'),
    ('regression/guard_controls_results.json', 'regression_v2/runs/guard_v2/guard_controls_results.json'),
    ('regression/private_audit_controls_exit_status.txt', 'regression_v2/runs/audit_v2.exit_status.txt'),
)]
MAP += [(ev(f'regression/fixture_states/{s}.diff'), f'{V}/regression_v2/runs/audit_v2/states/{s}.diff')
        for s in ('P_U', 'N1', 'N1b', 'N2', 'PA')]
MAP += [(ev(d), f'{V}/{s}') for d, s in (
    ('regression/phase1/README_regression.md', 'README_regression_ev_phase1.md'),
    ('regression/phase1/guard_controls_log.txt', 'regression/guard_controls_log.txt'),
    ('regression/phase1/private_audit_controls_log.txt', 'regression/private_audit_controls_log.txt'),
    ('regression/phase1/observation_private_audit_controls_log.txt', 'regression/runs/observe/private_audit_controls_log.txt'),
    ('regression/phase1/guard_controls_results.json', 'regression/runs/guard_v1/guard_controls_results.json'),
    ('regression/phase1/guard_v1.script_used.py.txt', 'regression/runs/guard_v1.script_used.py.txt'),
    ('regression/phase1/audit_v1.script_used.py.txt', 'regression/runs/audit_v1.script_used.py.txt'),
    ('process/subagent/verify_parity_repaired_v1.sh.txt', 'verify_parity_repaired_v1.sh'),
    ('process/subagent/README_regression_phase2_as_run.md', 'regression_v2/README_regression.md'),
    ('process/subagent/README_regression_phase1_as_run.md', 'regression/README_regression.md'),
)]
MAP += [(ev(f'process/subagent/{n}'), f'{V}/{n}') for n in (
    'spec_check.txt', 'make_repaired.py', 'verifier_diff_v1.txt', 'review_of_v2_lines.txt',
    'review_diff_v1_v2_mine.txt', 'status_step8.txt', 'status_after_controls.txt', 'tracked_check_after_controls.txt',
    'status_p2_step0.txt', 'status_p2_after_placement.txt', 'numstat_after_placement.txt', 'status_p3_end.txt',
    'status_p4_end.txt', 'status_p5_end.txt', 'status_p6_step0.txt', 'status_p6_after_step4.txt',
    'paper_pass1.md', 'paper_pass1.sha256', 'paper_pass1_draft1.md', 'cite_check.py', 'cite_check_pass1_out.txt',
    'p3_search.py', 'review_of_session_note.txt', 'p4_kt_grep2.txt', 'p4_kt_grep3.txt', 'p4_kt_grep4.txt',
    'word_count_main.py', 'word_count_main_v2.py', 'word_count_main_v3.py', 'make_main_v2.py', 'make_main_v2_b.py',
    'make_main_v3.py', 'last_map.tsv', 'make_last_stage.py', 'last_map_check_out.txt')]
MAP += [(ev(f'process/subagent/{n}'), f'{V}/snapshot_p6/{n}') for n in (
    'clock.txt', 'conduct.txt', 'failures.txt', 'steps_log.txt')]
MAP += [(ev(f'process/report_versions/{n}'), f'{V}/{n}') for n in (
    'main_text_v1.md', 'main_text_v1.sha256', 'word_count_main_v1_out.txt', 'cite_check_main_v1_out.txt',
    'main_text_v2.md', 'main_text_v2.sha256', 'word_count_main_v2_out.txt', 'cite_check_main_v2_out.txt',
    'changes_main_v1_to_v2.txt', 'main_text_v2_try1.md', 'changes_main_v1_to_v2_try1.txt',
    'cite_check_main_v2_try1_out.txt', 'word_count_main_v2_try1_out.txt', 'main_text_v3.md', 'main_text_v3.sha256',
    'word_count_main_v3_out.txt', 'cite_check_main_v3_out.txt', 'changes_main_v2_to_v3.txt')]
MAP += [(ev(f'process/{n}'), f'{V}/{n}') for n in (
    'review_of_session_texts_pass1.txt', 'review_of_session_texts_pass2.txt', 'failures_and_reruns.txt',
    'make_failures_and_reruns.py')]
SELF_GENERATED = {f'{V}/last_map.tsv', f'{V}/last_map_check_out.txt'}


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


session = {}
for line in open(SESSION_MANIFEST, encoding='utf-8'):
    fields = line.split()
    session[fields[2]] = fields[0]

# 1. the map and its check
with open(OUT_MAP, 'x', encoding='utf-8') as f:
    for dest, src in MAP:
        f.write(f'{dest}\t{src}\n')
problems, seen = [], set()
for dest, src in MAP:
    full_src = os.path.join(SP, src)
    if dest in seen:
        problems.append(f'destination twice: {dest}')
    seen.add(dest)
    if not (dest == REPORT or dest.startswith(EVREL + '/')) or '..' in dest.split('/'):
        problems.append(f'destination outside the report file and the evidence folder: {dest}')
    if dest.endswith(FORBIDDEN) or src.endswith(FORBIDDEN):
        problems.append(f'forbidden suffix: {dest} <- {src}')
    if os.path.lexists(os.path.join(REPO, dest)):
        problems.append(f'destination exists in REPO: {dest}')
    if dest in session:
        problems.append(f'destination held by the session manifest: {dest}')
    if src in SELF_GENERATED and src.endswith('last_map_check_out.txt'):
        continue
    if os.path.islink(full_src):
        problems.append(f'source is a link: {src}')
    elif not os.path.isfile(full_src):
        problems.append(f'source missing or not a regular file: {src}')
planned = {os.path.relpath(p, EVREL) for p in seen if p.startswith(EVREL + '/')}
planned |= {os.path.relpath(p, EVREL) for p in session if p.startswith(EVREL + '/')} | set(THIRTEEN)
named_ok = 0
for readme in ('README_regression_ev_phase2.md', 'README_regression_ev_phase1.md'):
    text = open(os.path.join(A, readme), encoding='utf-8').read()
    for tok in sorted(set(re.findall(r'\b((?:regression|process)/[A-Za-z0-9_./-]*[A-Za-z0-9_/])', text))):
        ok = any(p.startswith(tok) for p in planned) if tok.endswith('/') else tok in planned
        named_ok += ok
        if not ok:
            problems.append(f'{readme} names {tok}, which the planned folder does not hold')
    for tok in sorted(set(re.findall(r'`((?:docs|scripts)/[^`\s]*)`', text))):
        ok = os.path.exists(os.path.join(REPO, tok))
        named_ok += ok
        if not ok:
            problems.append(f'{readme} names {tok}, which REPO does not hold')
by_folder = defaultdict(lambda: [0, 0])
for dest, src in MAP:
    folder = os.path.dirname(dest)
    size = os.path.getsize(os.path.join(SP, src)) if os.path.isfile(os.path.join(SP, src)) else 0
    by_folder[folder][0] += 1
    by_folder[folder][1] += size
report_lines = [f'last_map.tsv: {len(MAP)} files ({len(MAP) - 1} in the evidence folder, 1 report file)',
                f'paths named by the two adapted READMEs and found: {named_ok}']
for folder in sorted(by_folder):
    report_lines.append(f'  {folder}: {by_folder[folder][0]} files, {by_folder[folder][1]} bytes'
                        + (' (this check output not yet counted)' if folder.endswith('process/subagent') else ''))
report_lines.append('map check: ' + ('all passed' if not problems else f'{len(problems)} PROBLEMS'))
report_lines += ['  PROBLEM: ' + p for p in problems]
with open(OUT_MAPCHECK, 'x', encoding='utf-8') as f:
    f.write('\n'.join(report_lines) + '\n')
print('\n'.join(report_lines))
if problems:
    sys.exit(1)

# 2. the tree and its manifest
place = os.path.join(STAGE, 'place')
os.makedirs(place)
manifest_lines = []
for dest, src in MAP:
    target = os.path.join(place, dest)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    if os.path.lexists(target):
        sys.exit(f'refusing to overwrite {target}')
    shutil.copyfile(os.path.join(SP, src), target)
    os.chmod(target, 0o644)
    manifest_lines.append(f'{sha(target)}  {os.path.getsize(target)}  {dest}  <-  SP/{src}')
for root, dnames, fnames in os.walk(STAGE):
    os.chmod(root, 0o755)
    for d in dnames:
        os.chmod(os.path.join(root, d), 0o755)
with open(os.path.join(STAGE, 'MANIFEST.txt'), 'x', encoding='utf-8') as f:
    f.write('\n'.join(manifest_lines) + '\n')
os.chmod(os.path.join(STAGE, 'MANIFEST.txt'), 0o644)

# 3. the tree check
tproblems, files = [], set()
listed = {}
for line in manifest_lines:
    fields = line.split()
    listed[fields[2]] = (fields[0], int(fields[1]), fields[4][3:])
for root, dnames, fnames in os.walk(place, followlinks=False):
    for d in dnames:
        st = os.lstat(os.path.join(root, d))
        if stat.S_ISLNK(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o755:
            tproblems.append(f'directory link or mode: {os.path.relpath(os.path.join(root, d), place)}')
    for fn in fnames:
        p = os.path.join(root, fn)
        rel = os.path.relpath(p, place)
        st = os.lstat(p)
        files.add(rel)
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
            tproblems.append(f'not a regular file: {rel}')
            continue
        if stat.S_IMODE(st.st_mode) != 0o644:
            tproblems.append(f'mode {oct(stat.S_IMODE(st.st_mode))}: {rel}')
        if rel.endswith(FORBIDDEN):
            tproblems.append(f'forbidden suffix: {rel}')
        if not (rel == REPORT or rel.startswith(EVREL + '/')):
            tproblems.append(f'outside the two allowed places: {rel}')
        if os.path.lexists(os.path.join(REPO, rel)):
            tproblems.append(f'destination exists in REPO: {rel}')
        if rel in session:
            tproblems.append(f'held by the session manifest: {rel}')
        if rel not in listed:
            tproblems.append(f'in the tree, not in the manifest: {rel}')
            continue
        digest, size, src = listed[rel]
        if st.st_size != size or sha(p) != digest:
            tproblems.append(f'differs from its manifest line: {rel}')
        if open(p, 'rb').read() != open(os.path.join(SP, src), 'rb').read():
            tproblems.append(f'differs from its source {src}: {rel}')
for rel in sorted(set(listed) - files):
    tproblems.append(f'in the manifest, not in the tree: {rel}')
total = sum(v[1] for v in listed.values())
tlines = [f'tree: {len(files)} files, {total} bytes; manifest lines: {len(listed)}; '
          f'MANIFEST.txt sha256 {sha(os.path.join(STAGE, "MANIFEST.txt"))}',
          'tree check: ' + ('all passed' if not tproblems else f'{len(tproblems)} PROBLEMS')]
tlines += ['  PROBLEM: ' + p for p in tproblems]
with open(OUT_TREECHECK, 'x', encoding='utf-8') as f:
    f.write('\n'.join(tlines) + '\n')
print('\n'.join(tlines))
sys.exit(1 if tproblems else 0)
