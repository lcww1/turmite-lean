"""make_stage_3.py — the subagent's third staging tree for the evidence folder (Phase 6, task C). Nothing is placed.

Usage: python3 -I make_stage_3.py dryrun | part1 | part2

Text and file processing only; it starts no process. It writes only under
/private/tmp/claude-501/s/287161708042/scratchpad/ssc/stage_3/ and the map
/private/tmp/claude-501/s/287161708042/scratchpad/ssc/stage_map_3.tsv, and never overwrites a file.

dryrun: writes nothing; prints the files of the scratch folder that would be neither placed nor left out with a
reason (expected: none), and the number of files of the map.
part1: writes the generated files (the four summaries of the shasum -c listings, one digest listing of the
development run's destination, one digest listing of the control inputs) under stage_3/generated/, then copies every
mapped file except the four logs, byte for byte, mode 644, to stage_3/place/<repository-relative path>, and writes the
map lines of these files.
part2 (after the four logs were closed by a command with a date -u reading): copies the four logs, appends their map
lines, writes stage_3/MANIFEST.txt (sha256, size, repository-relative path, source, separated by two spaces) and
stage_3/left_out.txt, and checks the tree: names only of [A-Za-z0-9_.-], no destination ending in .lean, .olean,
.ilean or .ndjson, no link, mode 644, every empty file one of the expected empty outputs, every byte equal to its
source, every file of the scratch folder placed or left out with a reason, and no name of an untracked file of the
author in any placed file (the names are read from the status outputs under private/ and never printed).
Changes against stage_2 (the Phase 6 brief, task C): subagent/report/ holds the files that built the third version
(the generator, the third version's template and the generator's output, the quotation, citation and word-count
checks with their outputs on the third version, the claims script with one claims list, the comparison of sections 3
to 7 with its output), with diff_v1_to_v2.txt, main_text_v1.md, diff_v2_to_v3.txt and main_text_v2.md; the second
version's template, claims script, claims lists and outputs are left out as superseded; subagent/phase6/ (this
script, the Phase 6 preflight and state check, the name check of task B with its output); left_out.txt names the
tree's own three lists and the superseded trees stage_1/ and stage_2/ with their maps.
"""
import hashlib
import os
import re
import stat
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record'
STAGE = A + '/stage_3'
PLACE = STAGE + '/place'
GEN = STAGE + '/generated'
MAP = A + '/stage_map_3.tsv'
EV = 'docs/m2_south_support_side_shared_base_curve_evidence'
SUB = EV + '/subagent'
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
MILESTONE_STATUS = {'TurmiteLean/Highways/PlateauSouthSupportSide/',
                    'docs/m2_south_support_side_shared_base_curve_evidence/',
                    'docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md',
                    'scripts/plateau_south_support_side/'}
GENERATED = [('phase1', 'tracked_check_summary.txt'), ('phase1b', 'tracked_check_2_summary.txt'),
             ('driver_development', 'tracked_check_p2_summary.txt'), ('runs_of_record', 'tracked_check_p3_summary.txt'),
             ('driver_development', 'dev_evidence_1_digests.txt'), ('controls', 'control_inputs_digests.txt')]
OWN_LIST = 'the staging tree\'s own list, written after the classification'


def dest_name(name):
    for ext in ('.lean', '.olean', '.ilean', '.ndjson'):
        if name.endswith(ext):
            return name + '.txt'
    return name


def sha_size(path):
    data = open(path, 'rb').read()
    return hashlib.sha256(data).hexdigest(), len(data)


def run_folder(folder, prefix):
    return [(EV + '/' + folder + '/start.txt', A + '/record_' + prefix + '_start.txt'),
            (EV + '/' + folder + '/end.txt', A + '/record_' + prefix + '_exit.txt')]


def rec_folder(src, folder):
    d = REC + '/' + src
    return [(EV + '/' + folder + '/' + dest_name(n), d + '/' + n) for n in sorted(os.listdir(d))]


def mapping_part1():
    m = []
    m.append((EV + '/verify_parity_output.txt', A + '/record_parity_run.txt'))
    m += run_folder('parity_run', 'parity')
    for src, folder, prefix in (('focused_f2_f3', 'focused_f2_f3', 'f2f3'),
                                ('focused_top_right_cell', 'focused_top_right_cell', 'trc'),
                                ('focused_lower_row_separation', 'focused_lower_row_separation', 'lrs'),
                                ('focused_south_support_side', 'focused', 'ssc')):
        m += rec_folder(src, folder)
        m += run_folder(folder + '_run', prefix)
        m.append((EV + '/' + folder + '_run/focused_run_output.txt', A + '/record_' + prefix + '_run.txt'))
    m += run_folder('repository_build_run', 'build')
    m.append((EV + '/repository_build_run/build_output.txt', A + '/record_build_run.txt'))
    groups = {
        'phase1': ['preflight.txt', 'dev_A_01.txt', 'build_SouthSide.txt', 'lean_SouthSide.txt',
                   'draft_SharedBaseCurve_v1.lean', 'dev_B_01.txt', 'build_SharedBaseCurve.txt',
                   'lean_SharedBaseCurve.txt', 'build_repository.txt', 'conform_template.lean', 'gen_conform.py',
                   'conform.lean', 'conform_out.txt', 'conform_out_body_1.txt', 'inventory.lean', 'inventory_out.txt',
                   'inventory_out_body_1.txt', 'inventory_statements.txt', 'inventory_statements_short.txt',
                   'scan_modules.py', 'scan.txt', 'statecheck.txt', 'tracked_check_meta.txt'],
        'phase1b': ['preflight_p1b.txt', 'SouthSide_v1.lean', 'diff_SouthSide_v1_v2.txt', 'build_SouthSide_2.txt',
                    'build_SharedBaseCurve_2.txt', 'lean_SouthSide_2.txt', 'lean_SharedBaseCurve_2.txt',
                    'build_repository_2.txt', 'conform_out_2.txt', 'conform_out_body_2.txt', 'inventory_out_2.txt',
                    'inventory_out_body_2.txt', 'scan_2.txt', 'statecheck_p1b.txt'],
        'driver_development': ['preflight_p2.txt', 'make_driver.py', 'driver_replacements.txt', 'driver_diff.txt',
                               'driver_diff_2.txt', 'model_vs_twomodule_neutralised.txt',
                               'expected_theorem_statements_lean.txt', 'expected_theorem_statements_lean_stderr.txt',
                               'dev_run_1.txt', 'dev_inventory.txt', 'statecheck_p2.txt'],
        'controls': ['make_controls.py', 'summarise_controls.py'],
        'runs_of_record': ['preflight_p3.txt', 'record_parity_compare.txt', 'record_parity_output_diff.txt',
                           'record_f2f3_compare.txt', 'record_trc_compare.txt', 'record_lrs_compare.txt',
                           'record_ssc_compare.txt', 'statecheck_p3_step4.txt', 'statecheck_p3.txt'],
        'phase4': ['preflight_p4.txt', 'reconcile_p4.txt', 'relative_paths_in_logs.txt', 'make_stage_1.py',
                   'statecheck_p4.txt'],
        'phase5': ['preflight_p5.txt', 'statecheck_p5.txt', 'check_names_p5.py', 'make_stage_2.py'],
        'phase6': ['preflight_p6.txt', 'statecheck_p6.txt', 'check_names_p6.py', 'check_names_p6_out.txt',
                   'make_stage_3.py'],
    }
    for g, names in groups.items():
        for n in names:
            m.append((SUB + '/' + g + '/' + dest_name(n), A + '/' + n))
    report = ['make_main_text_v1.py', 'main_text_v3_template.md', 'make_main_text_v3_out.txt', 'check_quotes_v1.py',
              'quote_check_main_text_v3_out.txt', 'check_cites_v1.py', 'cite_check_main_text_v3_out.txt',
              'count_words_v2.py', 'count_words_main_text_v3_out.txt', 'make_claims_v3.py', 'claims_v3.txt',
              'compare_sections_3_to_7.py', 'sections_3_to_7_v2_v3_compare.txt', 'diff_v1_to_v2.txt',
              'main_text_v1.md', 'diff_v2_to_v3.txt', 'main_text_v2.md']
    for n in report:
        m.append((SUB + '/report/' + n, A + '/final/' + n))
    cdir = A + '/controls'
    for n in sorted(os.listdir(cdir)):
        p = cdir + '/' + n
        if os.path.isfile(p):
            m.append((SUB + '/controls/' + dest_name(n), p))
    for g, n in GENERATED:
        m.append((SUB + '/' + g + '/' + n, GEN + '/' + n))
    return m


def mapping_part2():
    return [(SUB + '/logs/' + n, A + '/' + n) for n in LOGS]


def write_new(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x', encoding='utf-8') as fh:
        fh.write(text)


def dates_of(path):
    lines = open(path, encoding='utf-8').read().split('\n')
    return [lines[i + 1] for i, ln in enumerate(lines) if ln == '== date' and i + 1 < len(lines)]


def listing_summary(listing, recorded, start, end, note):
    p = A + '/' + listing
    data = open(p, 'rb').read()
    lines = data.decode('utf-8').split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    ok = sum(1 for ln in lines if ln.endswith(': OK'))
    return ('summary of %s (the full listing of a shasum -c run over the tracked baseline list; not placed)\n'
            'command, in the form recorded by the subagent: %s\n'
            '(the verbatim command text is not kept in a scratch file of the subagent)\n'
            'start: %s\nend: %s\n%s\n'
            'lines: %d\nlines ending in ": OK": %d\nother lines: %d\n'
            'sha256 of the full listing: %s\nsize of the full listing: %d bytes\n'
            % (listing, recorded, start, end, note, len(lines), ok, len(lines) - ok,
               hashlib.sha256(data).hexdigest(), len(data)))


def generate():
    os.makedirs(GEN)
    meta = open(A + '/tracked_check_meta.txt', encoding='utf-8').read().split('\n')
    s1 = meta[0].replace('start ', '', 1)
    e1 = meta[1].split(' end ', 1)[1]
    steps = open(A + '/steps_log.txt', encoding='utf-8').read().split('\n')

    def rec(n):
        return 'steps_log.txt line %d: %s' % (n, steps[n - 1].strip())

    items = [('tracked_check.txt', 'tracked_check_summary.txt', rec(76), s1, e1,
              'start and end: tracked_check_meta.txt, written by the same command')]
    for listing, out, n, sc in (('tracked_check_2.txt', 'tracked_check_2_summary.txt', 90, 'statecheck_p1b.txt'),
                                ('tracked_check_p2.txt', 'tracked_check_p2_summary.txt', 99, 'statecheck_p2.txt'),
                                ('tracked_check_p3.txt', 'tracked_check_p3_summary.txt', 111, 'statecheck_p3.txt')):
        d = dates_of(A + '/' + sc)
        items.append((listing, out, rec(n), d[0], d[-1],
                      'start and end: the date -u readings that open and close %s; the run lies between them' % sc))
    for listing, out, recorded, start, end, note in items:
        write_new(GEN + '/' + out, listing_summary(listing, recorded, start, end, note))
    d = A + '/dev_evidence_1'
    rows = ['digest listing of the destination of development run 1 (/private/tmp/claude-501/s/287161708042/scratchpad/'
            'ssc/dev_evidence_1), in place of its files: sha256, size, name; the run of record\'s five files, placed in '
            + EV + '/focused/, have the same names and bytes']
    for n in sorted(os.listdir(d)):
        h, s = sha_size(d + '/' + n)
        rows.append('%s  %d  %s' % (h, s, n))
    write_new(GEN + '/dev_evidence_1_digests.txt', '\n'.join(rows) + '\n')
    c = A + '/controls'
    rows = ['digest listing of the control inputs (the tampered and genuine copies under /private/tmp/claude-501/s/'
            '287161708042/scratchpad/ssc/controls/), in place of the copies themselves: sha256, size, path below '
            'controls/']
    count = 0
    for top in sorted(os.listdir(c)):
        p = c + '/' + top
        if not os.path.isdir(p):
            continue
        for root, dirs, files in os.walk(p):
            dirs.sort()
            for n in sorted(files):
                fp = os.path.join(root, n)
                h, s = sha_size(fp)
                rows.append('%s  %d  %s' % (h, s, os.path.relpath(fp, c)))
                count += 1
    rows.append('files: %d' % count)
    write_new(GEN + '/control_inputs_digests.txt', '\n'.join(rows) + '\n')


def place(mapping):
    lines = []
    for rel, src in mapping:
        for comp in rel.split('/'):
            if not NAME_OK.match(comp):
                sys.exit('bad name component: ' + rel)
        if os.path.islink(src) or not os.path.isfile(src):
            sys.exit('source is a link or not a file: ' + src)
        dst = PLACE + '/' + rel
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        data = open(src, 'rb').read()
        with open(dst, 'xb') as fh:
            fh.write(data)
        os.chmod(dst, 0o644)
        lines.append('%s\t%s' % (rel, src))
    return lines


def author_names():
    names = set()
    pd = A + '/private'
    for n in sorted(os.listdir(pd)):
        for ln in open(pd + '/' + n, encoding='utf-8', errors='replace').read().split('\n'):
            m = re.match(r'^\?\? (.+)$', ln)
            if m and m.group(1) not in MILESTONE_STATUS:
                names.add(m.group(1))
    return names


FINAL_REASONS = [
    (r'final/main_text_v3\.md$', 'the third version\'s text: the session places the report from the subagent\'s final '
                                 'version (Phase 6 brief, task C a)'),
    (r'final/main_text_v1_template(_[2-5])?\.md$', 'a superseded template of the first version: the third version '
                                                   'was made from main_text_v3_template.md, which is placed'),
    (r'final/main_text_v2_template\.md$', 'the second version\'s template, superseded: the third version was made '
                                          'from main_text_v3_template.md, which is placed'),
    (r'final/drafts/', 'a draft of the text, a generator or check output of a draft, or a trial run of the claims '
                       'script'),
    (r'final/(claims_v1\.txt|quote_check_main_text_v1_out\.txt|cite_check_main_text_v1_out\.txt|'
     r'make_main_text_v1_out\.txt)$', 'a claims list or a check output of the first version, superseded by those of '
                                       'the third version (the first version\'s text itself is placed)'),
    (r'final/(make_claims_v2\.py|claims_v2\.txt|claims_v2_r2\.txt|make_main_text_v2_out\.txt|'
     r'quote_check_main_text_v2_out\.txt|cite_check_main_text_v2_out\.txt|count_words_main_text_v2_out\.txt)$',
     'the claims script, a claims list or a check output of the second version, superseded by those of the third '
     'version (the second version\'s text itself is placed)'),
]


def classify_left(r):
    if r.startswith('private/'):
        return 'private', 'status outputs that hold the names of the author\'s untracked files: never staged'
    if r in ('tracked_check.txt', 'tracked_check_2.txt', 'tracked_check_p2.txt', 'tracked_check_p3.txt'):
        return 'listing', 'full listing of a shasum -c run: not placed; its summary file is placed'
    if r.startswith('dev_evidence_1/'):
        return 'dev', ('file of the development run\'s destination: a digest listing is placed in its stead (the run '
                       'of record\'s files, placed in ' + EV + '/focused/, are the same bytes)')
    if r.startswith('controls/') and r.count('/') >= 2:
        return 'controlinput', ('control input (tampered or genuine copy): the digest listing of the control inputs '
                                'is placed in its stead')
    if r.startswith('stage_1/') or r == 'stage_map_1.tsv':
        return 'stage1', 'the first staging tree, its generated sources, manifest and left-out list, and its map: ' \
                         'superseded by this tree'
    if r.startswith('stage_2/') or r == 'stage_map_2.tsv':
        return 'stage2', 'the second staging tree, its generated sources, manifest and left-out list, and its map: ' \
                         'superseded by this tree'
    for pat, why in FINAL_REASONS:
        if re.match(pat, r):
            return 'final', why
    return None, None


def scan_left(sources):
    left = []
    counts = {}
    problems = []
    for root, dirs, files in os.walk(A):
        if os.path.realpath(root).startswith(os.path.realpath(STAGE)):
            continue
        for n in files:
            fp = os.path.join(root, n)
            if fp == MAP or os.path.realpath(fp) in sources:
                continue
            r = os.path.relpath(fp, A)
            key, why = classify_left(r)
            if key is None:
                problems.append('neither placed nor left out with a reason: ' + r)
                continue
            counts[key] = counts.get(key, 0) + 1
            left.append((key, fp, why))
    return left, counts, problems


def check_and_finish(all_map):
    placed = []
    for root, dirs, files in os.walk(PLACE):
        for n in files:
            placed.append(os.path.relpath(os.path.join(root, n), PLACE))
    mapped = {rel: src for rel, src in all_map}
    if set(placed) != set(mapped):
        sys.exit('placed files differ from the map')
    empty_expected = {'expected_theorem_statements_lean_stderr.txt', 'record_parity_output_diff.txt'}
    problems = []
    empties = []
    manifest = []
    total = 0
    for rel in sorted(placed):
        p = PLACE + '/' + rel
        st = os.lstat(p)
        if stat.S_ISLNK(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o644:
            problems.append('mode or link: ' + rel)
        if rel.endswith(('.lean', '.olean', '.ilean', '.ndjson')):
            problems.append('extension: ' + rel)
        h, s = sha_size(p)
        hs, ss = sha_size(mapped[rel])
        if (h, s) != (hs, ss):
            problems.append('bytes differ from the source: ' + rel)
        if s == 0:
            base = os.path.basename(rel)
            if base in empty_expected or re.fullmatch(r'C[0-9]+[a-z]?\.(out|err)', base):
                empties.append(rel)
            else:
                problems.append('unexpected empty file: ' + rel)
        total += s
        manifest.append('%s  %d  %s  %s' % (h, s, rel, mapped[rel]))
    names = author_names()
    hits = []
    for rel in sorted(placed):
        text = open(PLACE + '/' + rel, 'rb').read().decode('utf-8', errors='replace')
        for i, ln in enumerate(text.split('\n'), 1):
            if any(nm in ln for nm in names):
                hits.append('%s line %d' % (rel, i))
    sources = {os.path.realpath(src) for src in mapped.values()}
    left, counts, more = scan_left(sources)
    problems += more
    out = ['left_out.txt — what of the subagent\'s scratch folder (' + A + ') is not in the third staging tree, and '
           'why', '']
    out.append('%s/private/ (%d files) -- status outputs that hold the names of the author\'s untracked files: never '
               'staged' % (A, counts.get('private', 0)))
    for key in ('listing', 'dev', 'final'):
        out.extend('%s -- %s' % (fp, why) for k, fp, why in sorted(left) if k == key and
                   not fp.startswith(A + '/final/drafts/'))
    out.append('%s/final/drafts/ (%d files) -- drafts of the text, generator and check outputs of drafts, trial runs '
               'of the claims script' % (A, sum(1 for k, fp, why in left if fp.startswith(A + '/final/drafts/'))))
    out.append('%s/controls/<input folders>/ (%d files) -- control inputs (tampered or genuine copies): the digest '
               'listing of the control inputs is placed in their stead' % (A, counts.get('controlinput', 0)))
    out.append('%s/stage_1/ and %s/stage_map_1.tsv (%d files) -- the first staging tree, its generated sources, '
               'manifest and left-out list, and its map: superseded by this tree' % (A, A, counts.get('stage1', 0)))
    out.append('%s/stage_2/ and %s/stage_map_2.tsv (%d files) -- the second staging tree, its generated sources, '
               'manifest and left-out list, and its map: superseded by this tree' % (A, A, counts.get('stage2', 0)))
    out.append('%s -- %s' % (MAP, OWN_LIST))
    out.append('%s/MANIFEST.txt -- %s' % (STAGE, OWN_LIST))
    out.append('%s/left_out.txt -- %s' % (STAGE, OWN_LIST))
    out.append('%s/place/ and %s/generated/ -- this staging tree: its copies, and the sources of its six generated '
               'files (each placed under the name that its map line gives)' % (STAGE, STAGE))
    out.append('')
    out.append('Placed although empty, as evidence that the output was empty (%d files):' % len(empties))
    out.extend('  ' + e for e in empties)
    write_new(STAGE + '/MANIFEST.txt', '\n'.join(manifest) + '\n')
    write_new(STAGE + '/left_out.txt', '\n'.join(out) + '\n')
    folders = sorted({os.path.dirname(r) for r in placed})
    print('files placed: %d; bytes: %d; folders holding files: %d' % (len(placed), total, len(folders)))
    for f in folders:
        print('  folder %s: %d files' % (f, sum(1 for r in placed if os.path.dirname(r) == f)))
    print('empty files placed as evidence: %d' % len(empties))
    print('author untracked names read: %d; placed lines holding one: %d' % (len(names), len(hits)))
    for h in hits:
        print('  HIT ' + h)
    print('left out: ' + ', '.join('%s %d' % (k, counts[k]) for k in sorted(counts)))
    print('problems: %d' % len(problems))
    for p in problems:
        print('  ' + p)
    if problems or hits:
        sys.exit(1)


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ('dryrun', 'part1', 'part2'):
        sys.exit('usage: make_stage_3.py dryrun|part1|part2')
    if sys.argv[1] == 'dryrun':
        mp = mapping_part1() + mapping_part2()
        missing = [src for rel, src in mp if not src.startswith(GEN) and not os.path.isfile(src)]
        sources = {os.path.realpath(src) for rel, src in mp}
        left, counts, problems = scan_left(sources)
        print('map lines: %d (generated: %d); missing sources: %d' % (len(mp), len(GENERATED), len(missing)))
        for s in missing:
            print('  missing source: ' + s)
        print('left out: ' + ', '.join('%s %d' % (k, counts[k]) for k in sorted(counts)))
        print('problems: %d' % len(problems))
        for p in problems:
            print('  ' + p)
        return
    if sys.argv[1] == 'part1':
        os.makedirs(PLACE)
        generate()
        lines = place(mapping_part1())
        with open(MAP, 'x', encoding='utf-8') as fh:
            fh.write('\n'.join(lines) + '\n')
        print('part1: %d files placed (the four logs not yet)' % len(lines))
    else:
        lines = place(mapping_part2())
        with open(MAP, 'a', encoding='utf-8') as fh:
            fh.write('\n'.join(lines) + '\n')
        all_map = [tuple(ln.split('\t')) for ln in open(MAP, encoding='utf-8').read().split('\n') if ln]
        check_and_finish(all_map)


main()
