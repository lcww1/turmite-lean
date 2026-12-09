"""Phase 6c, Task B: build the FOURTH staging tree of the subagent's work in scratch (text processing and byte copies
only; starts no process). Nothing is written outside /private/tmp/claude-501/s/287161708042/scratchpad/fcv.
The trees stage_1, stage_2 and stage_3 stay as they are. Against stage_3 this tree changes two folders:
- subagent/report/ documents the FOURTH version of the report: the generator, the template of the fourth version,
  the two scripts that made the third and the fourth templates from their predecessors (make_v3_template.py,
  make_v4_template.py), the quotation, citation and word-count checks with their outputs on the fourth version, the
  claims script of the fourth version with claims_v4.txt, the snapshot values of the fourth version and
  diff_v3_to_v4.txt; it keeps main_text_v1.md, main_text_v2.md, diff_v1_to_v2.txt and diff_v2_to_v3.txt and adds
  main_text_v3.md (the fourth version's text is not staged);
- subagent/phase6/ keeps its thirteen files and adds this script and the digest files of the preflight and state
  check of Phase 6c that do not lie under private/ (with the prefix p6c_ in their names);
everything else is planned as in stage_3 (p6b/stage_tree_3.py), with the generated summaries and digest listings made
again from the same sources.

Usage:
  python3 -I stage_tree_4.py main   # every file except the four logs
  python3 -I stage_tree_4.py logs   # the four logs, copied last (each already closed by its Phase 6c closing line)
"""
import hashlib
import os
import re
import shutil
import sys

SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
A = SP + '/fcv'
FIN = A + '/final'
P6C = SP + '/fcv_inputs_phase6c'
CK_OUT = SP + '/fcv_checkout/docs/m2_first_contact_visit_count_parity_outputs'
REC = SP + '/fcv_record'
ST = A + '/stage_4'
PLACE = ST + '/place'
GEN = ST + '/generated'
MAP = A + '/stage_map_4.tsv'
MANIFEST = ST + '/MANIFEST.txt'
EV = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence'
SUB = EV + '/subagent'
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_ENDINGS = ('.lean', '.olean', '.ilean', '.ndjson')

FOURTEEN = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
            'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
            'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
            'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
            'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt',
            'plateau_terminal_sliding_kernel_identities.txt']
FIVE_ENDINGS = ['kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt']
FOCUSED = [('focused_f2_f3', 'focused_f2_f3', 'plateau_slide_failure', 'f2f3'),
           ('focused_top_right_cell', 'focused_top_right_cell', 'plateau_top_right_cell', 'trc'),
           ('focused_lower_row_separation', 'focused_lower_row_separation', 'plateau_lower_row_separation', 'lrs'),
           ('focused_south_support_side', 'focused_south_support_side', 'plateau_south_support_side', 'sss'),
           ('focused', 'focused_first_contact_visit_count', 'plateau_first_contact_visit_count', 'fcv')]
RUN_DIR = {'f2f3': 'focused_f2_f3_run', 'trc': 'focused_top_right_cell_run', 'lrs': 'focused_lower_row_separation_run',
           'sss': 'focused_south_support_side_run', 'fcv': 'focused_run'}
PHASE1 = ['build_VisitCount.txt', 'build_ShortestGap.txt', 'lean_VisitCount.txt', 'lean_ShortestGap.txt',
          'build_repository.txt', 'lean_version.txt', 'probe_list.lean', 'probe_list_out.txt', 'vc_dev.lean',
          'vc_dev_out1.txt', 'vc_dev_out2.txt', 'vc_dev_out3.txt', 'vc_dev_scan1.txt', 'sg_dev.lean', 'sg_dev_out1.txt',
          'sg_dev_out2.txt', 'sg_dev_scan1.txt', 'sg_dev_scan2.txt', 'conform_head.lean', 'conform.lean',
          'conform_attempt1.lean', 'conform_out.txt', 'conform_out_attempt1.txt', 'gen_conform.py', 'inventory.lean',
          'inventory_out.txt', 'scan_modules.py', 'scan.txt']
PHASE1B = ['build_VisitCount_1b.txt', 'build_ShortestGap_1b.txt', 'lean_VisitCount_1b.txt', 'lean_ShortestGap_1b.txt',
           'conform_out_1b.txt', 'inventory_out_1b.txt', 'scan_1b.txt', 'vc_1b_diff.txt']
PHASE1C = ['inventory_out_1c.txt', 'build_VisitCount_1c.txt', 'build_ShortestGap_1c.txt', 'lean_VisitCount_1c.txt',
           'lean_ShortestGap_1c.txt', 'conform_out_1c.txt', 'scan_1c.txt', 'index_check.py', 'index_check_1c.txt',
           'vc_1b.lean', 'sg_1b.lean', 'vc_1c_diff.txt', 'sg_1c_diff.txt']
PHASE2 = ['make_driver.py', 'driver_replacements.txt', 'driver_diff.txt', 'driver_diff_attempt1_empty.txt',
          'expected_gen.txt', 'expected_gen_stderr.txt', 'dev_run_1.txt', 'inventory_dev_1.txt']
CONTROLS_TOP = ['manifest.tsv', 'results.txt', 'C13_stdout.txt', 'C13_stderr.txt', 'C15_before_ls.txt',
                'C15_before_sha.txt', 'C15_out.txt', 'C15_after_ls.txt', 'C15_after_sha.txt', 'C16_out.txt',
                'C16_after_ls.txt']
CONTROL_INPUT_DIRS = ['check', 'scan', 'src_genuine', 'src_extra', 'src_only_vc', 'src_only_sg', 'driver_copy']
PHASE3_PREFIXES = ('p3_table_', 'p3_pd_', 'p3_f23_', 'p3_trc_', 'p3_lrs_', 'p3_sss_', 'p3_fcv_', 'p3_fresh_',
                   'p3_frozen_', 'p3_ck_', 'p3_parity_output_diff')
PHASE4 = [('p4_inputs_digests.txt', A), ('p4_inputs_expected.txt', A), ('p4_frozen_step0.txt', A),
          ('p4_scratch_toplevel.txt', A), ('controls_summary.py', A + '/p4'), ('controls_summary_out.txt', A + '/p4'),
          ('record_digest.txt', A + '/p4'), ('stage_tree.py', A + '/p4')]
# (name under subagent/report/, the folder of its source)
REPORT = [('gen_main_text_v1.py', FIN), ('main_text_v4_template.md', FIN), ('make_v3_template.py', A + '/p6b'),
          ('make_v4_template.py', A + '/p6c'), ('quote_check.py', FIN), ('cite_check.py', FIN), ('count_words.py', FIN),
          ('quote_check_main_text_v4_out.txt', FIN), ('cite_check_main_text_v4_out.txt', FIN),
          ('count_main_text_v4_out.txt', FIN), ('claims_extract_v4.py', FIN), ('claims_v4.txt', FIN),
          ('snapshot_values_v4.txt', FIN), ('diff_v3_to_v4.txt', FIN), ('main_text_v1.md', FIN),
          ('main_text_v2.md', FIN), ('main_text_v3.md', FIN), ('diff_v1_to_v2.txt', FIN), ('diff_v2_to_v3.txt', FIN)]
PHASE5 = [('p5_inputs_expected.txt', A), ('p5_inputs_digests.txt', A), ('p5_frozen_step0.txt', A),
          ('p5_record_digest_step0.txt', A), ('p5_frozen_step4.txt', A), ('stage_tree_2.py', A + '/p5')]
# (destination name under subagent/phase6/, source path)
PHASE6 = [('stage_tree_3.py', A + '/p6b/stage_tree_3.py'),
          ('stage2_check_p6.py', A + '/p6/stage2_check_p6.py'),
          ('stage2_check_p6_out.txt', A + '/p6/stage2_check_p6_out.txt'),
          ('p6_inputs_expected.txt', A + '/p6_inputs_expected.txt'),
          ('p6_inputs_digests.txt', A + '/p6_inputs_digests.txt'),
          ('p6_frozen_step0.txt', A + '/p6/frozen_step0.txt'),
          ('p6_frozen_step4.txt', A + '/p6/frozen_step4.txt'),
          ('p6b_inputs_expected.txt', A + '/p6b/p6b_inputs_expected.txt'),
          ('p6b_inputs_digests.txt', A + '/p6b/p6b_inputs_digests.txt'),
          ('p6b_frozen_step0.txt', A + '/p6b/frozen_step0.txt'),
          ('p6b_record_digest_step0.txt', A + '/p6b/record_digest_step0.txt'),
          ('p6b_frozen_step3.txt', A + '/p6b/frozen_step3.txt'),
          ('p6b_record_digest_step3.txt', A + '/p6b/record_digest_step3.txt'),
          ('stage_tree_4.py', A + '/p6c/stage_tree_4.py'),
          ('p6c_inputs_expected.txt', A + '/p6c/p6c_inputs_expected.txt'),
          ('p6c_inputs_digests.txt', A + '/p6c/p6c_inputs_digests.txt'),
          ('p6c_frozen_step0.txt', A + '/p6c/frozen_step0.txt'),
          ('p6c_record_digest_step0.txt', A + '/p6c/record_digest_step0.txt'),
          ('p6c_frozen_step3.txt', A + '/p6c/frozen_step3.txt'),
          ('p6c_record_digest_step3.txt', A + '/p6c/record_digest_step3.txt')]
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
LISTINGS = [('tracked_check.txt', 'phase1', 'Phase 1, step 8', '17:03:22 (clock.txt: step 8 start)',
             '17:03:26 (steps_log.txt: step 8 end)'),
            ('tracked_check_1b.txt', 'phase1b', 'Phase 1b, step 6', '17:22:18 (clock.txt: Phase 1b step 6 start)',
             '17:22:23 (steps_log.txt: Phase 1b step 6 end)'),
            ('tracked_check_1c.txt', 'phase1c', 'Phase 1c, steps 5-6', '17:31:10 (clock.txt: Phase 1c step 6 start)',
             '17:31:14 (steps_log.txt: Phase 1c steps 5-6 end)'),
            ('tracked_check_p2.txt', 'driver_development', 'Phase 2, step 5',
             '17:48:02 (clock.txt: Phase 2 step 5 start)', '17:48:07 (steps_log.txt: Phase 2 step 5 end)'),
            ('p3_tracked_check_step16.txt', 'runs_of_record', 'Phase 3, step 16',
             '18:08:01 (clock.txt: Phase 3 step 16 start)', '18:08:05 (the command\'s own end reading; steps_log.txt)')]
P3_COMMAND = ('/usr/bin/shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_fcv/tracked.sha256 '
              '> "$F/p3_tracked_check_step16.txt" 2>&1   (F = /private/tmp/claude-501/s/287161708042/scratchpad/fcv; '
              'after the leading cd into the repository)')


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def dest_name(name):
    return name + '.txt' if name.endswith(BAD_ENDINGS) else name


def plan_main():
    pairs = []
    for n in FOURTEEN:
        pairs.append((EV + '/' + n, CK_OUT + '/' + n))
    pairs.append((EV + '/verify_parity_output.txt', A + '/record_parity_run.txt'))
    pairs.append((EV + '/parity_run/start.txt', A + '/record_parity_start.txt'))
    pairs.append((EV + '/parity_run/end.txt', A + '/record_parity_exit.txt'))
    for ev_dir, rec_dir, prefix, tag in FOCUSED:
        for n in ['toolchain.txt'] + [prefix + '_' + e for e in FIVE_ENDINGS]:
            pairs.append((EV + '/' + ev_dir + '/' + n, REC + '/' + rec_dir + '/' + n))
        run = EV + '/' + RUN_DIR[tag]
        pairs.append((run + '/start.txt', A + '/record_%s_start.txt' % tag))
        pairs.append((run + '/end.txt', A + '/record_%s_exit.txt' % tag))
        pairs.append((run + '/focused_run_output.txt', A + '/record_%s_run.txt' % tag))
    pairs.append((EV + '/repository_build_run/start.txt', A + '/record_build_start.txt'))
    pairs.append((EV + '/repository_build_run/end.txt', A + '/record_build_exit.txt'))
    pairs.append((EV + '/repository_build_run/build_output.txt', A + '/record_build_run.txt'))
    for n in PHASE1:
        pairs.append((SUB + '/phase1/' + dest_name(n), A + '/' + n))
    for n in PHASE1B:
        pairs.append((SUB + '/phase1b/' + dest_name(n), A + '/' + n))
    for n in PHASE1C:
        pairs.append((SUB + '/phase1c/' + dest_name(n), A + '/' + n))
    for n in PHASE2:
        pairs.append((SUB + '/driver_development/' + dest_name(n), A + '/' + n))
    pairs.append((SUB + '/controls/controls_prep.py', A + '/controls_prep.py'))
    for n in CONTROLS_TOP:
        pairs.append((SUB + '/controls/' + n, A + '/controls/' + n))
    for n in sorted(os.listdir(A)):
        if n.startswith(PHASE3_PREFIXES) and os.path.isfile(A + '/' + n) and n != 'p3_tracked_check_step16.txt':
            pairs.append((SUB + '/runs_of_record/' + n, A + '/' + n))
    for n in ['record_parity_lake_lines.txt'] + ['record_%s_warn_err.txt' % t for t in
                                                 ['parity', 'f2f3', 'trc', 'lrs', 'sss', 'fcv', 'build']]:
        pairs.append((SUB + '/runs_of_record/' + n, A + '/' + n))
    for n, d in PHASE4:
        pairs.append((SUB + '/phase4/' + n, d + '/' + n))
    for n, d in REPORT:
        pairs.append((SUB + '/report/' + dest_name(n), d + '/' + n))
    for n, d in PHASE5:
        pairs.append((SUB + '/phase5/' + n, d + '/' + n))
    for n, s in PHASE6:
        pairs.append((SUB + '/phase6/' + n, s))
    return pairs


def session_destinations():
    dests = set()
    part = 0
    with open(P6C + '/session_staging_listing.txt', encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line.startswith('Part 1'):
                part = 1
            elif line.startswith('Part 2'):
                part = 2
            elif line.startswith('Part 3'):
                part = 3
            elif line.strip():
                if part == 1 and '\t' in line:
                    dests.add(EV + '/' + line.split('\t')[0])
                elif part == 2 and not line.startswith(' '):
                    dests.add(EV + '/nanoda/' + line.strip())
                elif part == 3:
                    m = re.match(r'^(\S+?\.(?:txt|md|sha256|tsv))\b', line.strip())
                    if m:
                        name = m.group(1)
                        dests.add(name if name.startswith('docs/') else EV + '/' + name)
    return dests


def author_entries():
    own = ('TurmiteLean/Highways/PlateauFirstContactVisitCount/', 'scripts/plateau_first_contact_visit_count/',
           'docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md')
    entries = set()
    for n in os.listdir(A + '/private'):
        with open(A + '/private/' + n, encoding='utf-8', errors='replace') as f:
            for line in f:
                line = line.rstrip('\n')
                if line.startswith('?? ') and line[3:] not in own:
                    entries.add(line[3:].strip().strip('"').rstrip('/'))
    return sorted(entries)


def privacy_scan(paths):
    entries = author_entries()
    hits = []
    for p in paths:
        with open(p, encoding='utf-8', errors='replace') as f:
            text = f.read()
        idx = [i for i, e in enumerate(entries) if e and e in text]
        if idx:
            hits.append((p, idx))
    return len(entries), hits


def write_generated():
    os.makedirs(GEN, exist_ok=False)
    out = []
    for listing, where, phase, start, end in LISTINGS:
        p = A + '/' + listing
        with open(p, encoding='utf-8', errors='replace') as f:
            lines = f.read().split('\n')
        if lines and lines[-1] == '':
            lines = lines[:-1]
        ok = sum(1 for l in lines if l.endswith(': OK'))
        name = listing[:-4] + '_summary.txt'
        command = P3_COMMAND if listing.startswith('p3_') else (
            'shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_fcv/tracked.sha256 with the '
            'repository as working directory, its output redirected into ' + A + '/' + listing +
            ' (as steps_log.txt records it; the verbatim command line is in the session record, not in these logs)')
        body = ['summary of %s, the subagent\'s shasum -c over the baseline list of tracked files (%s); the full '
                'listing is not placed' % (listing, phase),
                'command as run: ' + command,
                'start (the state check that ran it): 2026-12-09 ' + start,
                'end: 2026-12-09 ' + end,
                'lines: %d' % len(lines),
                'lines ending ": OK": %d' % ok,
                'other lines: %d' % (len(lines) - ok),
                'sha256 of the full listing: %s' % sha(p),
                'size of the full listing: %d bytes' % os.path.getsize(p)]
        with open(GEN + '/' + name, 'x', encoding='utf-8') as f:
            f.write('\n'.join(body) + '\n')
        out.append((SUB + '/' + where + '/' + name, GEN + '/' + name))
    rows = []
    for n in sorted(os.listdir(A + '/dev_evidence_1')):
        p = A + '/dev_evidence_1/' + n
        rows.append('%s  %d  %s' % (sha(p), os.path.getsize(p), n))
    with open(GEN + '/dev_evidence_1_digests.txt', 'x', encoding='utf-8') as f:
        f.write('digests of the files of the development destination dev_evidence_1 (sha256  bytes  name); the run '
                'of record holds the same bytes\n' + '\n'.join(rows) + '\n')
    out.append((SUB + '/driver_development/dev_evidence_1_digests.txt', GEN + '/dev_evidence_1_digests.txt'))
    rows = []
    for d in CONTROL_INPUT_DIRS:
        for root, dirs, files in os.walk(A + '/controls/' + d):
            dirs.sort()
            for n in sorted(files):
                p = os.path.join(root, n)
                rows.append('%s  %d  %s' % (sha(p), os.path.getsize(p), os.path.relpath(p, A + '/controls')))
    with open(GEN + '/control_inputs_digests.txt', 'x', encoding='utf-8') as f:
        f.write('digests of the control inputs under controls/ (sha256  bytes  path), in place of the tampered '
                'copies themselves: %d files\n' % len(rows) + '\n'.join(rows) + '\n')
    out.append((SUB + '/controls/control_inputs_digests.txt', GEN + '/control_inputs_digests.txt'))
    return out


def check_names(pairs):
    bad = []
    for dest, _ in pairs:
        comps = dest.split('/')
        if any(not NAME_OK.match(c) for c in comps) or dest.endswith(BAD_ENDINGS):
            bad.append(dest)
    return bad


def place(pairs):
    for dest, src in pairs:
        if not os.path.isfile(src) or os.path.islink(src):
            raise SystemExit('source missing or a link: ' + src)
        target = PLACE + '/' + dest
        os.makedirs(os.path.dirname(target), exist_ok=True)
        if os.path.exists(target):
            raise SystemExit('destination exists: ' + target)
        shutil.copyfile(src, target)
        os.chmod(target, 0o644)
        if sha(target) != sha(src):
            raise SystemExit('copy differs: ' + target)


def record(pairs, mode):
    with open(MAP, mode, encoding='utf-8') as f:
        for dest, src in pairs:
            f.write('%s\t%s\n' % (dest, src))
    with open(MANIFEST, mode, encoding='utf-8') as f:
        for dest, src in pairs:
            t = PLACE + '/' + dest
            f.write('%s  %d  %s  %s\n' % (sha(t), os.path.getsize(t), dest, src))


def main():
    which = sys.argv[1]
    if which == 'main':
        pairs = plan_main()
        dests = [d for d, _ in pairs]
        if len(set(dests)) != len(dests):
            raise SystemExit('duplicate destinations')
        bad = check_names(pairs)
        if bad:
            raise SystemExit('bad names: %r' % bad)
        sess = session_destinations()
        clash = sorted(set(dests + [SUB + '/logs/' + l for l in LOGS]) & sess)
        print('session destinations read: %d; equal to one of mine: %d' % (len(sess), len(clash)))
        if clash:
            raise SystemExit('stopped before any copy: destinations equal to the session\'s %r' % clash)
        n_entries, hits = privacy_scan([s for _, s in pairs] + [A + '/' + l for l in LOGS])
        print('author entries checked: %d; files holding one: %d' % (n_entries, len(hits)))
        for p, idx in hits:
            print('  PRIVACY HIT (entry indices only):', p, idx)
        if hits:
            raise SystemExit('stopped before any copy: privacy hits')
        os.makedirs(ST, exist_ok=False)
        gen = write_generated()
        n_entries, hits = privacy_scan([s for _, s in gen])
        if hits:
            raise SystemExit('stopped: privacy hits in generated files %r' % hits)
        allpairs = sorted(pairs + gen)
        place(allpairs)
        record(allpairs, 'x')
        empty = [d for d, s in allpairs if os.path.getsize(s) == 0]
        print('placed %d files; empty files: %d' % (len(allpairs), len(empty)))
        for d in empty:
            print('  EMPTY', d)
        folders = {}
        for d, _ in allpairs:
            folders[d.rsplit('/', 1)[0]] = folders.get(d.rsplit('/', 1)[0], 0) + 1
        for k in sorted(folders):
            print('  folder %s: %d' % (k[len(EV):] or '/', folders[k]))
        staged_final = set(n for n, d in REPORT if d == FIN)
        print('final/ files not staged:', ' '.join(sorted(n for n in os.listdir(FIN) if n not in staged_final)))
    elif which == 'logs':
        for l in LOGS:
            with open(A + '/' + l, encoding='utf-8') as f:
                last = f.read().rstrip('\n').split('\n')[-1]
            if not last.startswith('=== the placed copy of %s ends here (subagent, Phase 6c Task B' % l):
                raise SystemExit('the last line of %s is not its Phase 6c closing line' % l)
        pairs = [(SUB + '/logs/' + l, A + '/' + l) for l in LOGS]
        n_entries, hits = privacy_scan([s for _, s in pairs])
        if hits:
            raise SystemExit('stopped: privacy hits in the logs %r' % hits)
        place(pairs)
        record(pairs, 'a')
        print('placed the four logs')
    total = sum(1 for _ in open(MANIFEST, encoding='utf-8'))
    size = sum(int(l.split('  ')[1]) for l in open(MANIFEST, encoding='utf-8'))
    print('manifest lines: %d; bytes placed: %d' % (total, size))


main()
