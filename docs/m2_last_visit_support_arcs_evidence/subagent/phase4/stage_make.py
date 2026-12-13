"""Task B of Phase 4 (maker: the subagent): the staging tree of the subagent's files for the evidence folder.
Python 3, standard library only, run as python3 -I. It starts no process: it reads files, writes the generated
summaries and digest listings under A/stage_gen/, copies byte for byte into A/stage_1/place/ at repository-relative
paths (mode 644, the log files last), and writes A/stage_map_1.tsv, A/stage_1/MANIFEST.txt and A/stage_1/left_out.txt.
Nothing is written into the worktree. Every file under A (outside stage_1/ and stage_gen/) is either placed or listed
in left_out.txt; the script stops if one is neither.
"""
import hashlib
import os
import re
import shutil
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
CK = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout/docs/m2_last_visit_support_arcs_parity_outputs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record'
BASELINE = '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_lvs/tracked.sha256'
EV = 'docs/m2_last_visit_support_arcs_evidence'
SUB = EV + '/subagent'
PLACE = A + '/stage_1/place'
GEN = A + '/stage_gen'
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
entries = []          # (repository-relative path, absolute source)
left = []             # (absolute path, reason)


def add(rel, src):
    entries.append((rel, src))


def sha(path):
    with open(path, 'rb') as h:
        return hashlib.sha256(h.read()).hexdigest()


def dest_name(name):
    for ext in ('.lean', '.olean', '.ilean', '.ndjson'):
        if name.endswith(ext):
            return name + '.txt'
    return name


os.makedirs(GEN, exist_ok=False)

# 1. the runs of record: the fourteen, the seven inherited fives, the new driver's five, the run folders
FOURTEEN = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
            'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
            'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
            'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
            'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt',
            'plateau_terminal_sliding_kernel_identities.txt']
for n in FOURTEEN:
    add(f'{EV}/{n}', f'{CK}/{n}')
add(f'{EV}/verify_parity_output.txt', f'{A}/record_parity_run.txt')
add(f'{EV}/parity_run/start.txt', f'{A}/record_parity_start.txt')
add(f'{EV}/parity_run/end.txt', f'{A}/record_parity_exit.txt')
FOCUSED = [('focused_f2_f3', 'f2f3', 'plateau_slide_failure'), ('focused_top_right_cell', 'trc', 'plateau_top_right_cell'),
           ('focused_lower_row_separation', 'lrs', 'plateau_lower_row_separation'),
           ('focused_south_support_side', 'sss', 'plateau_south_support_side'),
           ('focused_first_contact_visit_count', 'fcv', 'plateau_first_contact_visit_count'),
           ('focused_all_gap_sharing', 'ags', 'plateau_all_gap_sharing'),
           ('focused_north_edge_history', 'neh', 'plateau_north_edge_history')]
FIVE = ['toolchain.txt', '{t}_kernel_axiom_audit.txt', '{t}_kernel_declarations.txt', '{t}_kernel_identities.txt',
        '{t}_theorem_statements.txt']
for dest, tag, t in FOCUSED:
    for f in FIVE:
        n = f.format(t=t)
        add(f'{EV}/{dest}/{n}', f'{REC}/{dest}/{n}')
    add(f'{EV}/{dest}_run/start.txt', f'{A}/record_{tag}_start.txt')
    add(f'{EV}/{dest}_run/end.txt', f'{A}/record_{tag}_exit.txt')
    add(f'{EV}/{dest}_run/focused_run_output.txt', f'{A}/record_{tag}_run.txt')
for f in FIVE:
    n = f.format(t='plateau_last_visit_support_arcs')
    add(f'{EV}/focused/{n}', f'{REC}/focused_last_visit_support_arcs/{n}')
add(f'{EV}/focused_run/start.txt', f'{A}/record_lvs_start.txt')
add(f'{EV}/focused_run/end.txt', f'{A}/record_lvs_exit.txt')
add(f'{EV}/focused_run/focused_run_output.txt', f'{A}/record_lvs_run.txt')
add(f'{EV}/repository_build_run/start.txt', f'{A}/record_build_start.txt')
add(f'{EV}/repository_build_run/end.txt', f'{A}/record_build_exit.txt')
add(f'{EV}/repository_build_run/build_output.txt', f'{A}/record_build_run.txt')

# 2. the subagent's files, by phase
PHASE1 = ['preflight.txt', 'build_LastVisit.txt', 'build_LastVisit_2.txt', 'build_LastVisit_3.txt',
          'build_SupportArcs.txt', 'build_repository.txt', 'build_repository_2.txt', 'build_repository_status.txt',
          'lean_LastVisit.txt', 'lean_LastVisit_2.txt', 'lean_LastVisit_3.txt', 'lean_SupportArcs.txt',
          'conform.lean', 'conform_out.txt', 'conform_2.lean', 'conform_2_out.txt', 'conform_2_out_rerun.txt',
          'gen_conform.py', 'gen_conform_2.py', 'inventory.lean', 'inventory_out.txt', 'inventory_out_2.txt',
          'scan_tool.py', 'scan.txt', 'state_check.txt']
for n in PHASE1:
    add(f'{SUB}/phase1/{dest_name(n)}', f'{A}/{n}')
for n in sorted(os.listdir(f'{A}/dev')):
    add(f'{SUB}/phase1/drafts/{dest_name(n)}', f'{A}/dev/{n}')
PHASE2 = ['p2_preflight.txt', 'SupportArcs_before_0b.lean', 'SupportArcs_0b_diff.txt', 'p2_0b_status.txt',
          'build_SupportArcs_2.txt', 'lean_SupportArcs_2.txt', 'conform_2_out_after_0b.txt', 'inventory_out_3.txt',
          'scan_after_0b.txt', 'scan_after_0b_stdout.txt', 'p2_state_check.txt']
for n in PHASE2:
    add(f'{SUB}/phase2/{dest_name(n)}', f'{A}/{n}')
DRIVER = ['make_driver.py', 'driver_replacements.txt', 'driver_diff.txt', 'driver_diff_2.txt',
          'expected_theorem_statements_lean.txt', 'dev_run_1.txt', 'dev_inventory_listing.txt']
for n in DRIVER:
    add(f'{SUB}/phase2/driver_development/{n}', f'{A}/{n}')
PHASE2D = ['pre_2d_TheoremStatements.lean', 'pre_2d_verify_plateau_last_visit_support_arcs.sh', 'apply_2d.py',
           'diff_2d.txt', 'scan_2d.txt', 'dev_run_2.txt', 'p2d_state_check.txt']
for n in PHASE2D:
    add(f'{SUB}/phase2d/{dest_name(n)}', f'{A}/{n}')
add(f'{SUB}/controls/controls_prepare.py', f'{A}/controls_prepare.py')
control_inputs = []
for n in sorted(os.listdir(f'{A}/controls')):
    p = f'{A}/controls/{n}'
    if os.path.isdir(p):
        for root, dirs, files in os.walk(p):
            dirs.sort()
            for f in sorted(files):
                control_inputs.append(os.path.join(root, f))
    else:
        add(f'{SUB}/controls/{dest_name(n)}', p)
PHASE3 = ['p3_preflight.txt', 'p3_baseline_lstree.txt', 'p3_baseline_blob_sha256.txt', 'compare_run.py',
          'compare_output.py', 'p3_run1_check.txt', 'p3_run1_table.txt', 'p3_run1_output_diff.txt',
          'p3_step4.txt', 'p3_step4_ck_diffstat.txt', 'p3_driver_build_lines.txt', 'p3_state_check.txt',
          'p3_state_ck_diffstat.txt'] + [f'p3_run{i}_{k}.txt' for i in range(2, 9) for k in ('check', 'table')] + \
         ['p3_run9_check.txt']
for n in PHASE3:
    add(f'{SUB}/runs_of_record/{n}', f'{A}/{n}')
for n in ['p4_preflight.txt', 'p4_listing_A.txt', 'p4_root_and_audit_blobs.txt', 'stage_make.py']:
    add(f'{SUB}/phase4/{n}', f'{A}/{n}')

# 3. generated: digest listings in place of the development destinations and of the control inputs
for d, folder in (('dev_evidence_1', 'phase2/driver_development'), ('dev_evidence_2', 'phase2d')):
    out = [f'# sha256  size  name: the files of the development destination {A}/{d} (not placed: the new driver\'s '
           f'run of record, {EV}/focused/, holds the same five names; see the run outputs for the comparison)']
    for n in sorted(os.listdir(f'{A}/{d}')):
        p = f'{A}/{d}/{n}'
        out.append(f'{sha(p)}  {os.path.getsize(p)}  {n}')
        left.append((p, f'development destination; replaced by {SUB}/{folder}/{d}_digests.txt'))
    g = f'{GEN}/{d}_digests.txt'
    with open(g, 'x', encoding='utf-8') as h:
        h.write('\n'.join(out) + '\n')
    add(f'{SUB}/{folder}/{d}_digests.txt', g)
out = [f'# sha256  size  path under {A}/controls: the control inputs (altered copies of the development run\'s '
       f'outputs and of the module sources), not placed; their commands and results are in results.txt']
for p in control_inputs:
    out.append(f'{sha(p)}  {os.path.getsize(p)}  {os.path.relpath(p, A + "/controls")}')
    left.append((p, f'control input; replaced by {SUB}/controls/control_inputs_digests.txt'))
g = f'{GEN}/control_inputs_digests.txt'
with open(g, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
add(f'{SUB}/controls/control_inputs_digests.txt', g)

# 4. generated: one summary for each full shasum -c listing over the tracked list (the listings are not placed)
SUMS = [('tracked_check.txt', 'phase1', 'Sun Dec 13 00:39:25 UTC 2026', 'Sun Dec 13 00:39:32 UTC 2026',
         'steps_log.txt line 34 (Phase 1, step 8): the state check ran shasum -a 256 -c ' + BASELINE + ' with the '
         'worktree as working directory, output to ' + A + '/tracked_check.txt; the exact command line is not in the '
         'logs'),
        ('tracked_check_p2.txt', 'phase2', 'Sun Dec 13 01:06:33 UTC 2026', 'Sun Dec 13 01:06:40 UTC 2026',
         'steps_log.txt line 53 (Phase 2, step 5): shasum -a 256 -c ' + BASELINE + ', worktree as working directory, '
         'output to ' + A + '/tracked_check_p2.txt; the exact command line is not in the logs'),
        ('tracked_check_2d.txt', 'phase2d', 'Sun Dec 13 01:25:54 UTC 2026', 'Sun Dec 13 01:26:01 UTC 2026',
         'steps_log.txt line 70 (Phase 2d, step 6): shasum -c of ' + BASELINE + ', worktree as working directory, '
         'output to ' + A + '/tracked_check_2d.txt; the exact command line is not in the logs'),
        ('p3_state_shasum.txt', 'runs_of_record', 'Sun Dec 13 01:51:10 UTC 2026', 'Sun Dec 13 01:51:16 UTC 2026',
         'shasum -a 256 -c ' + BASELINE + ' > ' + A + '/p3_state_shasum.txt 2>&1 (inside the state check of Phase 3, '
         'step 9, with the worktree as working directory)')]
for n, folder, start, end, cmd in SUMS:
    p = f'{A}/{n}'
    with open(p, encoding='utf-8') as h:
        ls = h.read().split('\n')
    if ls and ls[-1] == '':
        ls.pop()
    ok = sum(1 for x in ls if x.endswith(': OK'))
    text = [f'summary of {p} (the full listing is not placed)',
            f'command as run: {cmd}',
            f'start (clock, the state check that ran it): {start}',
            f'end (clock): {end}',
            f'lines: {len(ls)}',
            f'lines ending in ": OK": {ok}',
            f'other lines: {len(ls) - ok}',
            f'sha256 of the full listing: {sha(p)}',
            f'size of the full listing: {os.path.getsize(p)} bytes']
    stem = n[:-4]
    g = f'{GEN}/{stem}_summary.txt'
    with open(g, 'x', encoding='utf-8') as h:
        h.write('\n'.join(text) + '\n')
    add(f'{SUB}/{folder}/{stem}_summary.txt', g)
    left.append((p, f'full shasum -c listing; replaced by {SUB}/{folder}/{stem}_summary.txt'))

# 5. the report's first version, its drafts and its checks: added in a later phase
for root, dirs, files in os.walk(f'{A}/final'):
    dirs.sort()
    for f in sorted(files):
        left.append((os.path.join(root, f), 'the report\'s text versions, templates and checks (a later phase)'))

# 5b. the staging script's own outputs and the generated files of its first run, which stopped before copying
for root, dirs, files in os.walk(f'{A}/stage_gen_attempt1'):
    dirs.sort()
    for f in sorted(files):
        left.append((os.path.join(root, f), 'generated by the first run of stage_make.py, which stopped before '
                                            'copying (its completeness check found its own output file)'))
for f in sorted(os.listdir(A)):
    if f.startswith('stage_make_out'):
        left.append((f'{A}/{f}', 'the standard output of a run of stage_make.py'))

# 6. the logs, LAST
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
for n in LOGS:
    add(f'{SUB}/logs/{n}', f'{A}/{n}')

# checks: names, duplicates, completeness
rels = [r for r, _ in entries]
assert len(rels) == len(set(rels)), 'duplicate destination'
for r in rels:
    for comp in r.split('/'):
        assert NAME_OK.match(comp), r
        assert 'report' not in comp.lower() and 'finding' not in comp.lower(), r
    assert not r.endswith(('.lean', '.olean', '.ilean', '.ndjson')), r
placed_sources = {s for _, s in entries}
left_paths = {p for p, _ in left}
unaccounted = []
for root, dirs, files in os.walk(A):
    dirs[:] = sorted(d for d in dirs if os.path.join(root, d) not in (A + '/stage_1', GEN))
    for f in sorted(files):
        p = os.path.join(root, f)
        if p not in placed_sources and p not in left_paths:
            unaccounted.append(p)
if unaccounted:
    print('UNACCOUNTED:', unaccounted)
    sys.exit(1)

# scan of the sources for agent ids and e-mail addresses
pat_agent = re.compile(r'agent-[0-9a-f]{8,}')
pat_mail = re.compile(r'[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}')
hits = []
for r, s in entries:
    with open(s, 'rb') as h:
        t = h.read().decode('utf-8', errors='replace')
    for pat, what in ((pat_agent, 'agent id'), (pat_mail, 'e-mail address')):
        m = pat.search(t)
        if m:
            hits.append(f'{r}: {what}: {m.group(0)!r}')
if hits:
    print('HOLDS AN AGENT ID OR AN E-MAIL ADDRESS:')
    print('\n'.join(hits))
    sys.exit(1)

# copy, byte for byte, mode 644, in order (the logs last)
os.makedirs(PLACE, exist_ok=False)
for r, s in entries:
    d = f'{PLACE}/{r}'
    os.makedirs(os.path.dirname(d), exist_ok=True)
    assert not os.path.exists(d), d
    shutil.copyfile(s, d)
    os.chmod(d, 0o644)
    assert sha(d) == sha(s), d
with open(f'{A}/stage_map_1.tsv', 'x', encoding='utf-8') as h:
    h.write(''.join(f'{r}\t{s}\n' for r, s in entries))
manifest = [f'{sha(f"{PLACE}/{r}")}  {os.path.getsize(f"{PLACE}/{r}")}  {r}  {s}' for r, s in entries]
with open(f'{A}/stage_1/MANIFEST.txt', 'x', encoding='utf-8') as h:
    h.write('\n'.join(manifest) + '\n')
empties = [r for r, s in entries if os.path.getsize(s) == 0]
lo = ['# left out of the staging tree, and why (absolute path  reason)']
lo += [f'{p}  {why}' for p, why in sorted(left)]
lo.append('# not left out but named here: the empty files that are staged, each the evidence that a captured output '
          '(standard output or error of a control, or a git diff --stat) was empty')
lo += [f'{r}' for r in empties]
lo.append('# not files of the subagent and not staged by it: the session\'s nanoda/, orchestrator_checks/, process/, '
          'README and manifest; the briefs and inputs of every phase')
with open(f'{A}/stage_1/left_out.txt', 'x', encoding='utf-8') as h:
    h.write('\n'.join(lo) + '\n')
total = sum(os.path.getsize(f'{PLACE}/{r}') for r in rels)
folders = sorted({os.path.dirname(r) for r in rels})
print(f'staged files: {len(entries)}; bytes: {total}; folders: {len(folders)}; left out: {len(left)}; '
      f'empty files staged: {len(empties)}')
for f in folders:
    print(f'  {f}: {sum(1 for r in rels if os.path.dirname(r) == f)}')
