# make_stage_2.py -- Phase 6b, B1 (staged as subagent/logs/make_stage_2.py): the subagent's staging tree 2.
# Plan: stage_map_1's 103 entries, except that p3_untracked_check.txt and the four shasum -c outputs over the tracked
# list are replaced by summaries and the 26 status and preflight files by the filtered copies of
# filter_untracked_names.py; added: the report's text work under subagent/text/ (A/final/ and A/final_work/, less the
# staging helpers and one name list), the later preflights, state checks and staging helpers under subagent/logs/,
# and the map line for the report. Before anything is copied, every planned source is checked for the author's
# untracked names (the 1,514 paths of B/untracked.sha256 and the 17 top-level entries of the status output); the tree
# is built only if none is found. Writes A/stage_2_work/summaries/, A/stage_map_2.tsv, A/stage_2_left_out.txt,
# A/stage_2/place/ and A/stage_2/MANIFEST.txt, all new (open 'x'/'xb'; mode 644, directories 755). Starts no process.
import hashlib
import os
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
B = SP + '/baseline_psf'
EVR = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
WORK = A + '/stage_2_work'
STAGE = A + '/stage_2'
MAP = A + '/stage_map_2.tsv'
LEFT = A + '/stage_2_left_out.txt'
REPORT_DEST = 'docs/m2_plateau_mask_arcs_slide_failure_report.md'
REPORT_SRC = A + '/final/main_text_v2.md'
REPORT_SHA = '90fbe2efffda342aac1bbcb22d5ed27fa8464d5ec855816fcfd4a54373c90e53'
OWN = ('docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md', 'TurmiteLean/Highways/PlateauSlideFailure/',
       'scripts/plateau_slide_failure/', 'docs/m2_plateau_mask_arcs_slide_failure_evidence/', REPORT_DEST)
FORBIDDEN_ENDINGS = ('.lean', '.olean', '.ilean', '.ndjson', '.DS_Store')
SUBFOLDERS = {'controls', 'driver_development', 'logs', 'phase1', 'runs_of_record', 'text'}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


# --- the plan ---
plan = {}
left = []
filtered = {}
for line in open(WORK + '/filtered_files.txt', encoding='utf-8').read().split('\n')[3:]:
    parts = line.split('  ')
    if len(parts) == 4:
        filtered[parts[0]] = int(parts[3])
assert len(filtered) == 26, len(filtered)
CHECKS = {'p2_tracked_check.txt': ('tracked', 'Phase 2, step 6'), 'p2b_tracked_check.txt': ('tracked', 'Phase 2b, step 4'),
          'p2c_tracked_check.txt': ('tracked', 'Phase 2c, step 4'), 'p3_tracked_check.txt': ('tracked', 'Phase 3, step 7'),
          'p3_untracked_check.txt': ('untracked', 'Phase 3, step 7')}
os.mkdir(WORK + '/summaries', 0o755)
replaced, filtered_staged, kept = [], [], []
for line in open(A + '/stage_map_1.tsv', encoding='utf-8').read().split('\n'):
    if not line.strip():
        continue
    dest, src = line.split('\t', 1)
    assert src.startswith('A/'), src
    rel = src[2:]
    if rel in CHECKS:
        kind, when = CHECKS[rel]
        data = open(A + '/' + rel, 'rb').read()
        text = data.decode('utf-8')
        lines = text.split('\n')[:-1] if text.endswith('\n') else text.split('\n')
        ok = sum(1 for l in lines if l.endswith(': OK'))
        listed = B + '/' + kind + '.sha256'
        names = ('it names each of the author\'s 1,514 untracked files' if kind == 'untracked' else
                 'it repeats the names of the 8,136 tracked files of the baseline list')
        summ = ('Summary of the subagent\'s file %s, which stays in its scratch folder (%s).\n'
                'Command: shasum -a 256 -c of SP/baseline_psf/%s.sha256 with the repository as working directory (%s).\n'
                'Lines: %d\nLines ending ": OK": %d\nOther lines: %d\n'
                'Exit status: not logged (the subagent\'s logs record the count of OK lines only).\n'
                'Full output: %d bytes, sha256 %s\n'
                'Summary made by make_stage_2.py in Phase 6b; the list checked: %s.sha256, %d bytes, sha256 %s\n'
                % (rel, names, kind, when, len(lines), ok, len(lines) - ok, len(data), hashlib.sha256(data).hexdigest(),
                   kind, os.path.getsize(listed), sha(listed)))
        spath = WORK + '/summaries/' + rel[:-4] + '_summary.txt'
        with open(spath, 'x', encoding='utf-8') as f:
            f.write(summ)
        plan[dest[:-4] + '_summary.txt'] = spath
        replaced.append(dest)
        left.append('%s | replaced by %s_summary.txt (%s)' % (rel, rel[:-4], names))
        continue
    if rel in filtered:
        plan[dest] = WORK + '/filtered/' + rel
        filtered_staged.append(dest)
        continue
    plan[dest] = A + '/' + rel
    kept.append(dest)
LOGS = EVR + 'subagent/logs/'
for name in ('p4_preflight.txt', 'p4_status_step0.txt', 'p4_status_step4.txt', 'p5_preflight.txt', 'p5_status_step0.txt',
             'p5_status_step3.txt', 'p5_digests_step3.txt', 'p6_preflight.txt', 'p6_status_step0.txt',
             'p6_status_stop.txt', 'p6_digests_stop.txt', 'p6b_preflight.txt', 'p6b_status_step0.txt'):
    plan[LOGS + name] = (WORK + '/filtered/' + name) if name in filtered else (A + '/' + name)
    if name in filtered:
        filtered_staged.append(LOGS + name)
for dest_name, src in (('make_stage_1.py', A + '/final_work/make_stage_1.py'), ('stage_map_1.tsv', A + '/stage_map_1.tsv'),
                       ('stage_1_MANIFEST.txt', A + '/stage_1/MANIFEST.txt'),
                       ('stage_1_left_out.txt', A + '/stage_1/left_out.txt'),
                       ('p5_digests_step3_only.txt', A + '/final_work/p5_digests_step3_only.txt'),
                       ('filter_untracked_names.py', A + '/final_work/filter_untracked_names.py'),
                       ('filtered_files.txt', WORK + '/filtered_files.txt'),
                       ('make_stage_2.py', A + '/final_work/make_stage_2.py'),
                       ('stage_map_2.tsv', MAP), ('stage_2_left_out.txt', LEFT)):
    plan[LOGS + dest_name] = src
TEXT = EVR + 'subagent/text/'
for f in sorted(os.listdir(A + '/final')):
    plan[TEXT + f] = A + '/final/' + f
AS_LOGS = {'make_stage_1.py', 'p5_digests_step3_only.txt', 'filter_untracked_names.py', 'make_stage_2.py'}
for f in sorted(os.listdir(A + '/final_work')):
    if f in AS_LOGS:
        continue
    if f == 'p5_scratch_lean_names.txt':
        left.append('final_work/%s | a list of the names of all .lean files in the shared scratch area, other '
                    'milestones\' folders included; an intermediate of Phase 5 (its count is in p5_taskb_facts_1.txt), '
                    'not needed: sha256 %s' % (f, sha(A + '/final_work/' + f)))
        continue
    assert TEXT + f not in plan, f
    plan[TEXT + f] = A + '/final_work/' + f
assert sha(REPORT_SRC) == REPORT_SHA
plan[REPORT_DEST] = REPORT_SRC

# --- checks before anything is built ---
for dest, src in plan.items():
    assert dest == REPORT_DEST or dest.startswith(EVR), dest
    assert not dest.endswith(FORBIDDEN_ENDINGS), dest
    if dest.startswith(EVR + 'subagent/'):
        assert dest[len(EVR + 'subagent/'):].split('/')[0] in SUBFOLDERS, dest
    if src not in (MAP, LEFT):
        assert os.path.isfile(src) and not os.path.islink(src), src
untracked = set()
for line in open(B + '/untracked.sha256', encoding='utf-8').read().split('\n'):
    if line.strip():
        untracked.add(line.split('  ', 1)[1])
tracked = set()
for line in open(B + '/tracked.sha256', encoding='utf-8').read().split('\n'):
    if line.strip():
        tracked.add(line.split('  ', 1)[1])
entries = [l[3:] for l in open(A + '/p6b_status_step0.txt', encoding='utf-8').read().split('\n')
           if l.startswith('?? ') and l[3:] not in OWN]
assert len(entries) == 17 and len(untracked) == 1514, (len(entries), len(untracked))
TOK = re.compile(r'(?:docs/postrelease_|backups/)[^\s`\'"<>|,;:()\[\]{}*]*')
starts = generic_backups = generic_pattern = tracked_hits = 0
violations, generic_where = [], []
for dest, src in sorted(plan.items()):
    if src in (MAP, LEFT):
        continue
    text = open(src, 'rb').read().decode('utf-8', errors='replace')
    for no, line in enumerate(text.split('\n'), 1):
        if line.startswith('?? backups/') or line.startswith('?? docs/postrelease_'):
            starts += 1
            violations.append((dest, no, 'line begins with an author entry'))
        if 'backups/' not in line and 'docs/postrelease_' not in line:
            continue
        for tok in TOK.findall(line):
            t = tok.rstrip('.')
            # the bare 'backups/' is the generic name of the author's top-level folder (the verbatim record names it
            # too); a path inside it, any of the 1,514 paths, or any of the 16 docs/postrelease_* entries is a violation
            if t in untracked or any(t.rstrip('/') == e.rstrip('/') or (e.endswith('/') and t.startswith(e))
                                     for e in entries if e != 'backups/') or (t.startswith('backups/') and t != 'backups/'):
                violations.append((dest, no, t))
            elif t == 'backups/':
                generic_backups += 1
                generic_where.append('%s:%d' % (dest[len(EVR):] if dest.startswith(EVR) else dest, no))
            elif t == 'docs/postrelease_':
                generic_pattern += 1
            elif t in tracked or any(p.startswith(t) for p in tracked):
                tracked_hits += 1
            else:
                violations.append((dest, no, 'unclassified: ' + t))
print('untracked-name check of every planned source: lines beginning "?? backups/" or "?? docs/postrelease_": %d; '
      'mentions of an untracked path or entry: %d; generic mentions of "backups/": %d; the pattern '
      '"docs/postrelease_*": %d; tracked docs/postrelease_ paths: %d' % (
          starts, len(violations), generic_backups, generic_pattern, tracked_hits))
if violations:
    for v in violations[:40]:
        print('  VIOLATION', v)
    raise SystemExit('untracked names found: stage 2 NOT built')

# --- the map and the list of what is left out ---
left.append('the 26 status and preflight files | staged as filtered copies (filtered_files.txt)')
left.append('stage_2_work/ | the filtered copies and summaries before they were copied into stage_2/place/')
left.append('stage_2/ | this staging tree; its MANIFEST.txt lies beside place/ and is not placed')
left.append('the items of stage_1_left_out.txt | as listed there (control folders, development destinations, ...)')
with open(MAP, 'x', encoding='utf-8') as f:
    for dest in sorted(plan):
        f.write('%s\t%s\n' % (dest, plan[dest]))
with open(LEFT, 'x', encoding='utf-8') as f:
    f.write('stage_2_left_out.txt -- what the subagent\'s staging tree 2 does not place as itself, and why (Phase 6b)\n')
    for l in left:
        f.write(l + '\n')

# --- the tree ---
os.mkdir(STAGE, 0o755)
os.mkdir(STAGE + '/place', 0o755)
made_dirs = 0
for dest in sorted(plan):
    if dest == REPORT_DEST:
        continue  # placed in B2 from its source; it is in the map and the MANIFEST
    dst = STAGE + '/place/' + dest
    parent = os.path.dirname(dst)
    if not os.path.isdir(parent):
        os.makedirs(parent, 0o755)
    data = open(plan[dest], 'rb').read()
    with open(dst, 'xb') as f:
        f.write(data)
    os.chmod(dst, 0o644)
    assert hashlib.sha256(open(dst, 'rb').read()).hexdigest() == hashlib.sha256(data).hexdigest(), dest
for root, dirs, files in os.walk(STAGE + '/place'):
    for d in dirs:
        os.chmod(os.path.join(root, d), 0o755)
        made_dirs += 1
with open(STAGE + '/MANIFEST.txt', 'x', encoding='utf-8') as f:
    for dest in sorted(plan):
        p = (STAGE + '/place/' + dest) if dest != REPORT_DEST else REPORT_SRC
        data = open(p, 'rb').read()
        f.write('%s  %d  %s  <-  %s\n' % (hashlib.sha256(data).hexdigest(), len(data), dest, plan[dest]))
files = [os.path.join(r, n) for r, ds, ns in os.walk(STAGE + '/place') for n in ns]
by = {}
for dest in plan:
    if dest.startswith(EVR + 'subagent/'):
        k = 'subagent/' + dest[len(EVR + 'subagent/'):].split('/')[0] + '/'
    elif dest == REPORT_DEST:
        k = 'report (map only)'
    else:
        k = dest[len(EVR):]
    by[k] = by.get(k, 0) + 1
print('map entries: %d (place/ files: %d, bytes %d; plus the report); directories under place/: %d' % (
    len(plan), len(files), sum(os.path.getsize(p) for p in files), made_dirs))
print('by folder: %r' % dict(sorted(by.items())))
print('against stage_1: kept unchanged %d; replaced by summaries %d; filtered copies %d (of which new %d); added %d' % (
    len(kept), len(replaced), len(filtered_staged), sum(1 for d in filtered_staged if d.startswith(LOGS)),
    len(plan) - len(kept) - len(replaced) - sum(1 for d in filtered_staged if not d.startswith(LOGS))))
print('empty files in place/: %r' % [p[len(STAGE + '/place/'):] for p in files if os.path.getsize(p) == 0])
print('generic "backups/" mentions at: %s' % '; '.join(generic_where[:30]))
