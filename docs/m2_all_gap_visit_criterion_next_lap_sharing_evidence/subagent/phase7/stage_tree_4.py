"""stage_tree_4.py (subagent scratch, Phase 7, Task C): the fourth staging tree. File copying, hashing and text
processing only; it starts no process. Usage:
  python3 -I stage_tree_4.py main
      copies every planned file except the four logs into A/stage_4/place/ at its repository-relative path (byte
      copies, exclusive creation, mode 644), after testing names, sources, the session's listing of Phase 7 and the
      author's untracked names
  python3 -I stage_tree_4.py logs '<date -u reading>'
      appends to each of the four logs one line saying that the staged copy ends there, with the reading, copies the
      logs and the main run's output, checks every placed file against its source, and writes A/stage_map_4.tsv,
      A/stage_4/MANIFEST.txt and A/stage_4/left_out.txt (exclusive creation)
The plan is that of stage_tree_3.py (the tree of Phase 6) with the changes of the Phase 7 brief: subagent/report/
holds what shows how the fourth version (main_text_v4_2.md, the second generation) was built (generator, its one
template, the script that made that template, the checks and the counting script with their outputs on it, its
claims list, the three diffs between consecutive versions, and the first three versions' texts) and, by the
subagent's choice as in Phase 6, what rebuilds the second version from the first version's template and the third
from the second's (those templates, the scripts that made them and the earlier check outputs); subagent/phase4/ to
subagent/phase6/ keep their files; a new subagent/phase7/. Unlike the earlier trees, the closing lines of the logs and
everything this script prints name files by complete path. Nothing under A/private/ is staged (excluded by its
complete path prefix). The names of the author's untracked files are read from my last status output only to test
that no staged file holds one; they are never printed or written."""
import hashlib
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/'
PRIVATE = A + 'private/'
FINAL = A + 'final/'
CK_OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout/docs/m2_all_gap_sharing_parity_outputs/'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/'
LISTING = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase7/session_staging_listing.txt'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
STAGE = A + 'stage_4/'
PLACE = STAGE + 'place/'
EV = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence'
S = EV + '/subagent'
STATUS = PRIVATE + 'status_p7_step4.txt'
MILESTONE = {'docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
             'TurmiteLean/Highways/PlateauAllGapSharing/', 'scripts/plateau_all_gap_sharing/'}
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_END = ('.lean', '.olean', '.ilean', '.ndjson')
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
          'p4_text_facts_5.txt', 'p4_text_facts_6.txt', 'p4_listing_1.txt', 'p4_stage_prep_1.txt', 'stage_tree.py',
          'stage_tree_main_out.txt', 'stage_tree_logs_out.txt', 'p4_frozen_check_step5.txt']
PHASE5 = ['p5_digests_step0.txt', 'p5_preflight_step0.txt', 'p5_frozen_check_step0.txt', 'p5_displays_1.txt',
          'p5_facts_1.txt', 'p5_check_names.py', 'p5_names_check_out.txt', 'p5_state_check_step4.txt',
          'p5_frozen_check_step4.txt', 'stage_tree_2.py', 'stage_tree_2_main_out.txt']
PHASE6 = ['p6_digests_step0.txt', 'p6_preflight_step0.txt', 'p6_frozen_check_step0.txt'] + [
    f'p6_displays_{k}.txt' for k in range(1, 10)] + ['p6_check_names.py', 'p6_names_check_out.txt',
                                                     'p6_state_check_step4.txt', 'p6_frozen_check_step4.txt',
                                                     'stage_tree_3.py', 'stage_tree_3_main_out.txt']
PHASE7 = ['p7_digests_step0.txt', 'p7_preflight_step0.txt', 'p7_frozen_check_step0.txt'] + [
    f'p7_displays_{k}.txt' for k in range(1, 9)] + ['p7_check_names.py', 'p7_names_check_out.txt',
                                                    'p7_state_check_step4.txt', 'p7_frozen_check_step4.txt',
                                                    'stage_tree_4.py']
REPORT_V4 = ['build_text_3.py', 'main_text_template_v19.md', 'make_template_v19.py', 'make_template_v19_out.txt',
             'build_main_text_v4_2_out.txt', 'check_quotes.py', 'quote_check_main_text_v4_2_out.txt', 'check_blocks.py',
             'block_check_main_text_v4_2_out.txt', 'check_cites.py', 'cite_check_main_text_v4_2_out.txt',
             'count_words_2.py', 'count_main_text_v4_2_out.txt', 'check_claims_7.py', 'check_claims_2.py',
             'claims_v4_2.txt', 'claims_v4_2_run_out.txt', 'diff_v1_to_v2.txt', 'diff_v2_to_v3_2.txt',
             'diff_v3_2_to_v4_2.txt', 'main_text_v1.md', 'main_text_v2.md', 'main_text_v3_2.md']
REPORT_V3 = ['main_text_template_v16.md', 'make_template_v16.py', 'make_template_v16_out.txt',
             'build_main_text_v3_2_out.txt', 'quote_check_main_text_v3_2_out.txt', 'block_check_main_text_v3_2_out.txt',
             'cite_check_main_text_v3_2_out.txt', 'count_main_text_v3_2_out.txt', 'check_claims_4.py',
             'claims_v3_2.txt', 'claims_v3_2_run_out.txt']
REPORT_V2 = ['main_text_template_v13.md', 'make_template_v14.py', 'main_text_template_v14.md',
             'build_main_text_v2_out.txt', 'quote_check_main_text_v2_out.txt', 'block_check_main_text_v2_out.txt',
             'cite_check_main_text_v2_out.txt', 'count_words.py', 'count_main_text_v2_out.txt', 'claims_v2.txt',
             'claims_v2_run_out.txt']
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
                          ('phase4', PHASE4), ('phase5', PHASE5), ('phase6', PHASE6), ('phase7', PHASE7)):
        for name in names:
            plan.append((f'{S}/{folder}/{dest_name(name)}', A + name))
    for name in CONTROLS:
        plan.append((f'{S}/controls/{dest_name(name.split("/")[-1])}', A + name))
    for name in sorted(os.listdir(A + 'controls/out')):
        plan.append((f'{S}/controls/out/{dest_name(name)}', f'{A}controls/out/{name}'))
    for name in REPORT_V4 + REPORT_V3 + REPORT_V2:
        plan.append((f'{S}/report/{dest_name(name)}', FINAL + name))
    return plan


def plan_logs():
    plan = [(f'{S}/logs/{name}', A + name) for name in LOGS]
    plan.append((f'{S}/phase7/stage_tree_4_main_out.txt', A + 'stage_tree_4_main_out.txt'))
    return plan


def untracked_names():
    names = []
    with open(STATUS, encoding='utf-8') as handle:
        for line in handle.read().split('\n'):
            if line.startswith('?? ') and line[3:] not in MILESTONE:
                names.append(line[3:].strip('"').encode('utf-8'))
    return names


def session_destinations():
    names = set()
    part = 0
    with open(LISTING, encoding='utf-8') as handle:
        for line in handle.read().split('\n'):
            if line.startswith('Part 1'):
                part = 1
                continue
            if line.startswith('Part 2'):
                part = 2
                continue
            if line.startswith('Part 3'):
                part = 3
                continue
            first = line.split('\t')[0].strip()
            if not first or first.startswith('(') or ' ' in first:
                continue
            if part == 1 or part == 3:
                names.add(first if first.startswith('docs/') else f'{EV}/{first}')
            elif part == 2:
                names.add(f'{EV}/nanoda/{first}')
    return names


def validate(plan, untracked, session):
    problems, held = [], []
    seen = set()
    for dest, src in plan:
        if dest in seen:
            problems.append(f'duplicate destination {PLACE}{dest}')
        seen.add(dest)
        if dest in session:
            problems.append(f'destination equal to one of the session listing: {PLACE}{dest}')
        if src.startswith(PRIVATE):
            problems.append(f'source under the private folder: {src}')
        if os.path.islink(src) or not os.path.isfile(src):
            problems.append(f'source is not a regular file: {src}')
        parts = dest.split('/')
        for k, part in enumerate(parts):
            if not NAME_OK.match(part):
                problems.append(f'name with a character outside [A-Za-z0-9_.-]: {PLACE}{dest}')
            prescribed = part == 'report' and k > 0 and parts[k - 1] == 'subagent'
            if ('report' in part.lower() and not prescribed) or 'finding' in part.lower():
                problems.append(f'name holding an excluded word: {PLACE}{dest}')
        if dest.endswith(BAD_END):
            problems.append(f'destination with an excluded ending: {PLACE}{dest}')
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
    plan = plan_main()
    untracked = untracked_names()
    session = session_destinations()
    problems, held = validate(plan, untracked, session)
    print(f'planned files: {len(plan)}; names of untracked files of the author tested: {len(untracked)}; destinations '
          f'of the session listing tested: {len(session)}')
    for problem in problems:
        print('PROBLEM', problem)
    for dest, src, hits in held:
        print(f'HOLDS AN UNTRACKED NAME (entries {hits}): {src}')
    if problems or held:
        sys.exit('stopped before copying')
    total = copy(plan)
    empty = [dest for dest, src in plan if os.path.getsize(src) == 0]
    print(f'copied {len(plan)} files, {total} bytes, into {PLACE}; empty files among them: {len(empty)}')


SUPERSEDED_V4 = ('main_text_template_v17.md', 'make_template_v17.py', 'make_template_v17_out.txt', 'check_claims_5.py',
                 'main_text_template_v18.md', 'make_template_v18.py', 'make_template_v18_out.txt', 'check_claims_6.py',
                 'build_main_text_v4_out.txt', 'diff_v3_2_to_v4.txt')
SUPERSEDED_V3 = ('main_text_template_v15.md', 'make_template_v15.py', 'build_main_text_v3_out.txt', 'diff_v2_to_v3.txt',
                 'check_claims_3.py')


def reason(path):
    rel = path[len(A):]
    name = rel.split('/')[-1]
    if rel.startswith('final/drafts/'):
        return 'a draft, a try or the output of one (the brief: no try, no draft)'
    if rel.startswith('final/'):
        if name == 'main_text_v4_2.md':
            return 'the fourth version itself, from which the session places the report (the brief)'
        if name == 'main_text_v4.md':
            return (f'the fourth version as first generated (2026-12-10 03:14:59 GMT), superseded before its checks by '
                    f'{FINAL}main_text_v4_2.md after the possible breaches found on review ({A}failures.txt, 03:22:02)')
        if name in SUPERSEDED_V4:
            return (f'belongs to a superseded template of the fourth version (v17, never generated, or v18, which '
                    f'produced {FINAL}main_text_v4.md)')
        if name == 'main_text_v3.md':
            return (f'the third version as first generated (2026-12-10 02:20:05 GMT), superseded before its checks by '
                    f'{FINAL}main_text_v3_2.md ({A}failures.txt, 02:39:44 and 02:40:58)')
        if name in SUPERSEDED_V3:
            return f'belongs to the superseded first generation of the third version ({FINAL}main_text_v3.md)'
        if name.startswith('main_text_template_v'):
            return ('a superseded template (the brief: only the template that produced the fourth version; v13, v14 and '
                    'v16 are kept so that the second, third and fourth versions can be rebuilt from their predecessors\' '
                    'templates)')
        if name in ('build_text.py', 'build_text_2.py'):
            return f'a superseded generator ({FINAL}build_text_3.py produced the second, third and fourth versions)'
        if name.startswith('trim_template'):
            return 'a script that made a superseded template (a try in the sense of the brief)'
        if name == 'check_claims.py' or 'v1' in name:
            return 'a check, claims list or build output of the first version'
        return 'not one of the files that the brief lists for subagent/report/'
    if rel.startswith('stage_1/') or rel == 'stage_map_1.tsv':
        return 'the first staging tree and its records, superseded'
    if rel.startswith('stage_2/') or rel == 'stage_map_2.tsv':
        return 'the second staging tree and its records, superseded'
    if rel.startswith('stage_3/') or rel == 'stage_map_3.tsv':
        return 'the third staging tree and its records, superseded by this one'
    if rel.startswith('stage_4/') or rel == 'stage_map_4.tsv':
        return 'this staging tree and its records'
    if rel.startswith('dev_evidence_1/'):
        return f'the development destination of Phase 2; {A}dev_evidence_1_digests.txt stands in its place'
    if rel.startswith('controls/'):
        return (f'a control input (tampered or genuine copy); {A}controls/manifest.txt, their digest listing, stands in '
                f'its place')
    if name in ('tracked_check.txt', 'tracked_check_p2.txt', 'tracked_check_p3.txt'):
        return 'a full shasum -c listing over the tracked list; its summary file is placed'
    if name in ('stage_tree_2_logs_out.txt', 'stage_tree_3_logs_out.txt'):
        return 'the logs-mode output of a superseded staging tree, written after that tree was complete'
    if name == 'stage_tree_4_logs_out.txt':
        return 'written after the tree was complete'
    return 'written after the tree was complete, or not planned'


def logs_mode(reading):
    for name in LOGS:
        with open(A + name, 'a', encoding='utf-8') as handle:
            handle.write(f'\n[{reading}] The copy of this log staged in the fourth staging tree as {PLACE}{S}/logs/{name}, '
                         f'for the repository path {REPO}{S}/logs/{name}, ends with this line.\n')
    plan_l = plan_logs()
    untracked = untracked_names()
    session = session_destinations()
    problems, held = validate(plan_l, untracked, session)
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
            print(f'MISMATCH {PLACE}{dest}')
        mode = os.stat(PLACE + dest).st_mode & 0o777
        if mode != 0o644:
            print(f'MODE {oct(mode)} {PLACE}{dest}')
        manifest.append(f'{sha(placed)}  {len(placed)}  {dest}  {src}')
        mapping.append(f'{dest}\t{src}')
        total += len(placed)
    on_disk, links = [], 0
    for root, dirs, files in os.walk(PLACE):
        for name in files:
            full = os.path.join(root, name)
            links += 1 if os.path.islink(full) else 0
            on_disk.append(full[len(PLACE):])
    extra = sorted(set(on_disk) - {d for d, s in plan})
    write_new(A + 'stage_map_4.tsv', '\n'.join(mapping) + '\n')
    write_new(STAGE + 'MANIFEST.txt', '\n'.join(manifest) + '\n')
    sources = {s for d, s in plan}
    skipped = [PRIVATE, PLACE, A + 'stage_1/place/', A + 'stage_2/place/', A + 'stage_3/place/']
    left = [f'left out of the fourth staging tree {PLACE} (Task C of Phase 7), and why; written by {A}stage_tree_4.py '
            f'(logs); paths complete',
            f'{PRIVATE} (every file): the status outputs of all phases; never staged, by the brief.']
    for root, dirs, files in os.walk(A):
        if any((root + '/').startswith(prefix) for prefix in skipped):
            continue
        for name in sorted(files):
            full = os.path.join(root, name)
            if full not in sources and not full.startswith(PRIVATE):
                left.append(f'{full}: {reason(full)}')
    left.append(f'{A}stage_1/place/ (every file): the first staging tree, superseded.')
    left.append(f'{A}stage_2/place/ (every file): the second staging tree, superseded.')
    left.append(f'{A}stage_3/place/ (every file): the third staging tree, superseded by this one.')
    left.append('No file was left out for holding a name of an untracked file of the author: the test found none.')
    write_new(STAGE + 'left_out.txt', '\n'.join(left) + '\n')
    empty = [dest for dest, src in plan if os.path.getsize(PLACE + dest) == 0]
    folders = sorted({os.path.dirname(d) for d, s in plan})
    print(f'logs appended and copied; planned files {len(plan)}; placed files on disk {len(on_disk)}; links {links}; '
          f'extra {len(extra)}; mismatches {mismatch}; bytes {total}; folders {len(folders)}; empty files {len(empty)}; '
          f'left-out lines {len(left)}')
    for dest in empty:
        print(f'empty: {PLACE}{dest}')
    for folder in folders:
        print(f'folder: {PLACE}{folder} ({sum(1 for d, s in plan if os.path.dirname(d) == folder)} files)')


if sys.argv[1] == 'main':
    main_mode()
elif sys.argv[1] == 'logs':
    logs_mode(sys.argv[2])
else:
    sys.exit('usage: main | logs <reading>')
