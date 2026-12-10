"""stage_tree.py (subagent scratch, Phase 4, Task B). File copying, hashing and text processing only; it starts no
process. Usage:
  python3 -I stage_tree.py main
      writes the three summaries of the tracked-list checks and the digest listing of the development destination
      into A (new files), then copies every planned file except the four logs into A/stage_1/place/ at its
      repository-relative path (byte copies, exclusive creation, mode 644)
  python3 -I stage_tree.py logs '<date -u reading>'
      appends to each of the four logs one line saying that the placed copy ends there, with the reading, copies the
      logs and the main run's output, checks every placed file against its source, and writes A/stage_map_1.tsv,
      A/stage_1/MANIFEST.txt and A/stage_1/left_out.txt (exclusive creation)
Nothing under A/private/ is staged (excluded by its full path prefix). The names of the author's untracked files are
read from my last status output only to test that no staged file holds one; they are never printed or written."""
import hashlib
import os
import re
import sys
import time

A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/'
PRIVATE = A + 'private/'
FINAL = A + 'final/'
CK_OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout/docs/m2_all_gap_sharing_parity_outputs/'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/'
STAGE = A + 'stage_1/'
PLACE = STAGE + 'place/'
EV = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence'
S = EV + '/subagent'
STATUS = PRIVATE + 'status_p4_step0.txt'
MILESTONE = {'docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
             'TurmiteLean/Highways/PlateauAllGapSharing/', 'scripts/plateau_all_gap_sharing/'}
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_END = ('.lean', '.olean', '.ilean', '.ndjson')
CHECKS = [  # listing, summary written into A, folder of the stage tree, phase, clock lines, step-log lines
    ('tracked_check.txt', 'tracked_check_summary.txt', 'phase1', 1,
     'start: clock.txt line "step 8 shasum -c start: Wed Dec  9 23:16:45 UTC 2026"; end: clock.txt line "step 8 shasum -c '
     'end: Wed Dec  9 23:16:50 UTC 2026"',
     'command as run (steps_log.txt line 87): shasum -a 256 -c '
     '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_agv/tracked.sha256 -> '
     '/private/tmp/claude-501/s/287161708042/scratchpad/agv/tracked_check.txt'),
    ('tracked_check_p2.txt', 'tracked_check_p2_summary.txt', 'driver_development', 2,
     'start: within the state check whose clock line is "Phase 2 step 5 state check start: Wed Dec  9 23:42:15 UTC 2026"; '
     'end: not read separately, the next clock line is "Phase 2 end-of-phase log entries: Wed Dec  9 23:43:26 UTC 2026"',
     'command: the step log records its counts (steps_log.txt line 165), not its text; its listing is this file, '
     'made from the list /private/tmp/claude-501/s/287161708042/scratchpad/baseline_agv/tracked.sha256 by shasum -a 256 -c'),
    ('tracked_check_p3.txt', 'tracked_check_p3_summary.txt', 'runs_of_record', 3,
     'start: within the state check whose clock line is "Phase 3 step 8 build notice received, step 9 state check: Wed Dec  '
     '9 23:57:20 UTC 2026"; end: not read separately, the next clock line is "Phase 3 end-of-phase log entries: Wed Dec  '
     '9 23:57:49 UTC 2026"',
     'command: the step log records its exit status and counts (steps_log.txt lines 272 and 273), not its text; its '
     'listing is this file, made from the list '
     '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_agv/tracked.sha256 by shasum -a 256 -c'),
]
PHASE1 = ['build_VisitCriterion.txt', 'build_NextLapSharing.txt', 'build_repository.txt', 'dev_VisitCriterion_1.txt',
          'dev_NextLapSharing_1.txt', 'lean_VisitCriterion.txt', 'lean_NextLapSharing.txt', 'compare_helpers.py',
          'compare_helpers_A.txt', 'compare_helpers_B.txt', 'probe_modules.lean', 'probe_modules_out.txt',
          'gen_conform.py', 'gen_conform_out.txt', 'gen_conform_2_out.txt', 'conform_head.lean.txt',
          'conform_head_2.lean.txt', 'conform_tail.lean.txt', 'conform.lean', 'conform_out.txt', 'conform_2.lean',
          'conform_out_2.txt', 'compare_signatures.txt', 'inventory.lean', 'inventory_out.txt', 'inventory_2.lean',
          'inventory_out_2.txt', 'inventory_types.lean', 'inventory_types_out.txt', 'scan_modules.py', 'scan.txt',
          'tracked_check_summary.txt']
DRIVER = ['make_driver.py', 'make_driver_dry_run_1.txt', 'make_driver_write.txt', 'driver_replacements.txt',
          'theorem_statements_out.txt', 'theorem_statements_err.txt', 'theorem_statements_status.txt',
          'make_driver_copy_expected.txt', 'driver_diff.txt', 'driver_diff_2.txt', 'dev_run_1.txt', 'dev_inventory.txt',
          'dev_evidence_1_digests.txt', 'tracked_check_p2_summary.txt']
CONTROLS = ['prep_controls.py', 'prep_controls_out.txt', 'controls/results.txt', 'controls/manifest.txt',
            'controls/C15_before.txt', 'controls/C15_after.txt', 'controls/C16_after.txt']
RUNS = ['p3_frozen.sha256', 'p3_freshness.txt', 'p3_run1_listing.txt', 'p3_run1_compare.txt', 'p3_run1_cmp.txt',
        'p3_run1_output_diff.txt', 'p3_run2_summary.txt', 'p3_run3_summary.txt', 'p3_run4_summary.txt',
        'p3_run5_summary.txt', 'p3_run6_summary.txt', 'p3_run7_summary.txt', 'compare_outputs.py',
        'p3_frozen_check_final.txt', 'tracked_check_p3_summary.txt']
PHASE4 = ['p4_frozen_check_step0.txt', 'p4_source_displays_1.txt', 'p4_source_displays_2.txt', 'p4_source_displays_3.txt',
          'p4_text_facts_1.txt', 'p4_text_facts_2.txt', 'p4_text_facts_3.txt', 'p4_text_facts_4.txt',
          'p4_text_facts_5.txt', 'p4_text_facts_6.txt', 'p4_listing_1.txt', 'p4_stage_prep_1.txt', 'stage_tree.py']
FOCUSED = [('f2f3', 'focused_f2_f3'), ('trc', 'focused_top_right_cell'), ('lrs', 'focused_lower_row_separation'),
           ('sss', 'focused_south_support_side'), ('fcv', 'focused_first_contact_visit_count')]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_bytes(path):
    with open(path, 'rb') as handle:
        return handle.read()


def dest_name(name):
    return name + '.txt' if name.endswith(BAD_END) else name


def plan_main():
    plan = []
    for name in sorted(os.listdir(CK_OUT)):
        plan.append((f'{EV}/{name}', CK_OUT + name))
    plan.append((f'{EV}/verify_parity_output.txt', A + 'record_parity_run.txt'))
    plan.append((f'{EV}/parity_run/start.txt', A + 'record_parity_start.txt'))
    plan.append((f'{EV}/parity_run/end.txt', A + 'record_parity_exit.txt'))
    for key, folder in FOCUSED:
        for name in sorted(os.listdir(REC + folder)):
            plan.append((f'{EV}/{folder}/{name}', f'{REC}{folder}/{name}'))
        plan.append((f'{EV}/{folder}_run/start.txt', f'{A}record_{key}_start.txt'))
        plan.append((f'{EV}/{folder}_run/end.txt', f'{A}record_{key}_exit.txt'))
        plan.append((f'{EV}/{folder}_run/focused_run_output.txt', f'{A}record_{key}_run.txt'))
    for name in sorted(os.listdir(REC + 'focused_all_gap_sharing')):
        plan.append((f'{EV}/focused/{name}', f'{REC}focused_all_gap_sharing/{name}'))
    plan.append((f'{EV}/focused_run/start.txt', A + 'record_agv_start.txt'))
    plan.append((f'{EV}/focused_run/end.txt', A + 'record_agv_exit.txt'))
    plan.append((f'{EV}/focused_run/focused_run_output.txt', A + 'record_agv_run.txt'))
    plan.append((f'{EV}/repository_build_run/start.txt', A + 'record_build_start.txt'))
    plan.append((f'{EV}/repository_build_run/end.txt', A + 'record_build_exit.txt'))
    plan.append((f'{EV}/repository_build_run/build_output.txt', A + 'record_build_run.txt'))
    for folder, names in (('phase1', PHASE1), ('driver_development', DRIVER), ('runs_of_record', RUNS),
                          ('phase4', PHASE4)):
        for name in names:
            plan.append((f'{S}/{folder}/{dest_name(name)}', A + name))
    for name in CONTROLS:
        plan.append((f'{S}/controls/{dest_name(name.split("/")[-1])}', A + name))
    for name in sorted(os.listdir(A + 'controls/out')):
        plan.append((f'{S}/controls/out/{dest_name(name)}', f'{A}controls/out/{name}'))
    return plan


def plan_logs():
    plan = [(f'{S}/logs/{name}', A + name) for name in LOGS]
    plan.append((f'{S}/phase4/stage_tree_main_out.txt', A + 'stage_tree_main_out.txt'))
    return plan


def untracked_names():
    names = []
    with open(STATUS, encoding='utf-8') as handle:
        for line in handle.read().split('\n'):
            if line.startswith('?? ') and line[3:] not in MILESTONE:
                names.append(line[3:].strip('"').encode('utf-8'))
    return names


def validate(plan, untracked):
    problems, held = [], []
    seen = set()
    for dest, src in plan:
        if dest in seen:
            problems.append(f'duplicate destination {dest}')
        seen.add(dest)
        if src.startswith(PRIVATE) or src.startswith(FINAL):
            problems.append(f'source under a folder that is never staged: {src}')
        if os.path.islink(src) or not os.path.isfile(src):
            problems.append(f'source is not a regular file: {src}')
        parts = dest.split('/')
        for part in parts:
            if not NAME_OK.match(part):
                problems.append(f'name with a character outside [A-Za-z0-9_.-]: {dest}')
            if 'report' in part.lower() or 'finding' in part.lower():
                problems.append(f'name holding an excluded word: {dest}')
        if dest.endswith(BAD_END):
            problems.append(f'destination with an excluded ending: {dest}')
        data = read_bytes(src)
        hits = [k for k, name in enumerate(untracked, 1) if name and name in data]
        if hits:
            held.append((dest, src, hits))
    return problems, held


def copy(plan):
    total = 0
    for dest, src in plan:
        data = read_bytes(src)
        target = PLACE + dest
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, 'xb') as handle:
            handle.write(data)
        os.chmod(target, 0o644)
        total += len(data)
    return total


def write_new(path, text):
    with open(path, 'x', encoding='utf-8') as handle:
        handle.write(text)


def main_mode():
    for listing, summary, folder, phase, clock, command in CHECKS:
        data = read_bytes(A + listing)
        lines = data.decode('utf-8').split('\n')
        if lines and lines[-1] == '':
            lines = lines[:-1]
        ok = sum(1 for line in lines if line.endswith(': OK'))
        mtime = time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime(os.stat(A + listing).st_mtime))
        write_new(A + summary, f'summary of the full listing {A}{listing} (Phase {phase}; the listing itself is not '
                               f'placed)\n{command}\n{clock}\nlisting last modified: {mtime}\nlines: {len(lines)}\n'
                               f'lines ending in ": OK": {ok}\nother lines: {len(lines) - ok}\n'
                               f'sha256 of the full listing: {sha(data)}\nsize of the full listing: {len(data)} bytes\n'
                               f'written by {A}stage_tree.py (main)\n')
        print(f'written {A}{summary}: lines {len(lines)}, OK {ok}, other {len(lines) - ok}')
    rows = []
    for name in sorted(os.listdir(A + 'dev_evidence_1')):
        data = read_bytes(f'{A}dev_evidence_1/{name}')
        rows.append(f'{sha(data)}  {len(data)}  {name}')
    write_new(A + 'dev_evidence_1_digests.txt', f'digests of the development destination {A}dev_evidence_1/ (Phase 2, '
                                                f'development run 1), in place of its files: sha256  size  name\n'
                                                + '\n'.join(rows) + '\n')
    print(f'written {A}dev_evidence_1_digests.txt: {len(rows)} files')
    # the control inputs: every file of controls/ that is not an output, a results file or a listing is in manifest.txt
    listed = {}
    for line in read_bytes(A + 'controls/manifest.txt').decode('utf-8').split('\n'):
        parts = line.split(' ')
        if len(parts) == 3 and parts[0].startswith(A + 'controls/'):
            listed[parts[0]] = (int(parts[1]), parts[2])
    inputs = []
    for root, dirs, files in os.walk(A + 'controls'):
        for name in files:
            path = os.path.join(root, name)
            rel = path[len(A + 'controls/'):]
            if rel.startswith('out/') or rel in ('results.txt', 'manifest.txt', 'C15_before.txt', 'C15_after.txt',
                                                 'C16_after.txt'):
                continue
            inputs.append(path)
    same = sum(1 for p in inputs if p in listed and listed[p] == (len(read_bytes(p)), sha(read_bytes(p))))
    print(f'control inputs on disk: {len(inputs)}; listed in manifest.txt: {len(listed)}; listed with equal size and '
          f'sha256: {same}; on disk but not listed: {len([p for p in inputs if p not in listed])}')
    plan = plan_main()
    untracked = untracked_names()
    problems, held = validate(plan, untracked)
    print(f'planned files: {len(plan)}; names of untracked files of the author tested: {len(untracked)}')
    for problem in problems:
        print('PROBLEM', problem)
    for dest, src, hits in held:
        print(f'HOLDS AN UNTRACKED NAME (entries {hits}): {src}')
    if problems or held:
        sys.exit('stopped before copying')
    total = copy(plan)
    empty = [dest for dest, src in plan if os.path.getsize(src) == 0]
    print(f'copied {len(plan)} files, {total} bytes, into {PLACE}; empty files among them: {len(empty)}')


def logs_mode(reading):
    for name in LOGS:
        with open(A + name, 'a', encoding='utf-8') as handle:
            handle.write(f'\n[{reading}] The copy of this log placed as {S}/logs/{name} ends with this line.\n')
    plan_l = plan_logs()
    untracked = untracked_names()
    problems, held = validate(plan_l, untracked)
    for problem in problems:
        print('PROBLEM', problem)
    for dest, src, hits in held:
        print(f'HOLDS AN UNTRACKED NAME (entries {hits}): {src}')
    if problems or held:
        sys.exit('stopped before copying the logs')
    copy(plan_l)
    plan = plan_main() + plan_l
    manifest, mapping, total, mismatch = [], [], 0, 0
    for dest, src in plan:
        placed = read_bytes(PLACE + dest)
        source = read_bytes(src)
        if placed != source:
            mismatch += 1
            print(f'MISMATCH {dest}')
        mode = os.stat(PLACE + dest).st_mode & 0o777
        if mode != 0o644:
            print(f'MODE {oct(mode)} {dest}')
        manifest.append(f'{sha(placed)}  {len(placed)}  {dest}  {src}')
        mapping.append(f'{dest}\t{src}')
        total += len(placed)
    on_disk = []
    for root, dirs, files in os.walk(PLACE):
        for name in files:
            on_disk.append(os.path.join(root, name)[len(PLACE):])
    extra = sorted(set(on_disk) - {d for d, s in plan})
    write_new(A + 'stage_map_1.tsv', '\n'.join(mapping) + '\n')
    write_new(STAGE + 'MANIFEST.txt', '\n'.join(manifest) + '\n')
    empty = [dest for dest, src in plan if os.path.getsize(PLACE + dest) == 0]
    folders = sorted({os.path.dirname(d) for d, s in plan})
    left = [
        f'left out of the staging tree {PLACE} (Task B of Phase 4), and why; written by {A}stage_tree.py (logs)',
        f'{PRIVATE}: every file (the status outputs of all phases); never staged, by the brief.',
        f'{FINAL}: the text versions, templates, generator scripts and checks of Task A; the brief adds them in a later '
        f'phase.',
        f'{A}tracked_check.txt, {A}tracked_check_p2.txt, {A}tracked_check_p3.txt: the full shasum -c listings over the '
        f'tracked list; replaced by the three _summary.txt files, by the brief.',
        f'{A}dev_evidence_1/ (5 files): the development destination; replaced by dev_evidence_1_digests.txt (its files '
        f'equal those of the run of record by the session\'s item F3).',
        f'{A}controls/ inputs (the copies in C1/ to C24/, C10a/ to C17i_b/, C11c_driver/, scan/, src_extra/, '
        f'src_genuine/, src_only_next/, src_only_visit/): the tampered and genuine control inputs; replaced by '
        f'controls/manifest.txt, their digest listing.',
        f'{A}stage_tree_logs_out.txt and every later file: written after the tree was complete.',
        f'{A}stage_map_1.tsv, {STAGE}MANIFEST.txt and this file: the staging records themselves.',
        'No file was left out for holding a name of an untracked file of the author: the test found none.',
    ]
    write_new(STAGE + 'left_out.txt', '\n'.join(left) + '\n')
    print(f'logs appended and copied; planned files {len(plan)}; placed files on disk {len(on_disk)}; extra {len(extra)}; '
          f'mismatches {mismatch}; bytes {total}; folders {len(folders)}; empty files {len(empty)}')
    for dest in empty:
        print(f'empty: {dest}')
    for folder in folders:
        print(f'folder: {folder} ({sum(1 for d, s in plan if os.path.dirname(d) == folder)} files)')


if sys.argv[1] == 'main':
    main_mode()
elif sys.argv[1] == 'logs':
    logs_mode(sys.argv[2])
else:
    sys.exit('usage: main | logs <reading>')
