"""Sixth commit attempt, steps 0b (support), 0c and 0d (maker: the subagent). Read-only on the worktree; text
processing and hashing only; it starts no process. Usage: python3 -I c5_checks.py LSFILES_OUTPUT OUTFILE
The figures are those of the sixth commit brief. Step 0b support: a listing for each of the eight entries of the
README's section "The parts of this folder", and for the paragraph "Who made what" of the commit message.
"""
import hashlib
import os
import re
import stat
import sys

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
INC = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit'
EVR = 'docs/m2_last_visit_support_arcs_evidence'
EV = WT + '/' + EVR
REPORT = 'docs/m2_last_visit_support_arcs_report.md'
RECORD = 'docs/m2_last_visit_support_arcs_instruction_verbatim.md'
MODULES = ['TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean',
           'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean']
DRIVER = ['scripts/plateau_last_visit_support_arcs/' + n for n in
          ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt',
           'verify_plateau_last_visit_support_arcs.sh']]
FROZEN = {RECORD: '040a08db169dc1bedd279c9c85a69e77f383b7fef61654d1dcb02529f3d0a015',
          MODULES[0]: 'c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c',
          MODULES[1]: '43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33',
          DRIVER[0]: '4f1e8dc545256177968ed9fcd1206318735f4cc10dda46ed3f7e5611cf0d9f24',
          DRIVER[1]: '76b1093f03a899694f60a4d5036edeb98799bb2b6a3bda43f895b696c86affa6',
          DRIVER[2]: 'b1b111872a99e8ebf2c87ac89aa40763e6ecec7d279096ae5f4e0bfd95db7807',
          DRIVER[3]: 'd52aa2322a5bff0b8e2015ad7cce37a1d3f1bf90f768006d120a096a9e34b190',
          DRIVER[4]: '9176a8fac85bf2ae429cba384148787ded1fd6af435cb0462bb0134ff1fcc087'}
SIX = {REPORT: ('dfe9620fec351b0646b18027c696951ebb17d47b07b5fe512158a93d65ab2cc3', 1070),
       EVR + '/README.md': ('1a6f08bb7fffd595ed890109954d9c7bde0af420dd0908da1ca35616f6ea9759', 400),
       EVR + '/nanoda/README.md': ('3374958a7f29039c3352ac5382e64bb0397249633b05888110836b47e3522093', 137),
       EVR + '/process/commit_message.txt': ('232cc4d2927da583f0ed5a3ff13d03fa59bf85dce0ebe1bd06bcaa32d61dd141', 396),
       EVR + '/process/my_failures.txt': ('2ccd90db3765c1d0a24f1d51fba3aa447954a1b6a7f79caa5b50cc2963903ebf', 242),
       EVR + '/MANIFEST.sha256': ('d60e240af8b2609b4ed2da28f36679a1e5d9528bf902958ecee3d50ed0de6dd9', 807)}
ATTEMPTS = {EV + '/process/subagent_files_of_commit_attempt_%d' % i: ['c%d_preflight.txt' % (i - 1),
            'c%d_checks.py' % (i - 1), 'c%d_checks_out.txt' % (i - 1), 'c%dd_ls_files_others.txt' % (i - 1)]
            for i in (1, 2, 3, 4, 5)}
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
ls_path, out_path = sys.argv[1:3]
out, bad = [], []


def sha(p):
    with open(p, 'rb') as h:
        return hashlib.sha256(h.read()).hexdigest()


def nlines(p):
    with open(p, 'rb') as h:
        return h.read().count(b'\n')


def note(ok, text):
    out.append(('ok   ' if ok else 'FAIL ') + text)
    if not ok:
        bad.append(text)


with open(f'{INC}/paths_to_stage.txt', encoding='utf-8') as h:
    raw = h.read()
plist = raw.split('\n')
if raw.endswith('\n'):
    plist.pop()
pset = set(plist)
ev = [p[len(EVR) + 1:] for p in plist if p.startswith(EVR + '/')]


def files_in(folder):
    return sorted(p[len(folder):] for p in ev if p.startswith(folder) and '/' not in p[len(folder):])


def subfolders(folder):
    return sorted({p[len(folder):].split('/')[0] for p in ev if p.startswith(folder) and '/' in p[len(folder):]})


# ---- 0b support: the eight entries of "The parts of this folder"
top = files_in('')
outputs = [f for f in top if f not in ('README.md', 'MANIFEST.sha256', 'verify_parity_output.txt')]
note(len(top) == 17 and len(outputs) == 14 and 'verify_parity_output.txt' in top,
     f'0b entry 1: top level of EV: {len(top)} files = README, manifest, verify_parity_output.txt and '
     f'{len(outputs)} others; parity_run/: {files_in("parity_run/")}')
out.append(f'0b: top-level folders of EV: {subfolders("")}')
inh = ['focused_f2_f3', 'focused_top_right_cell', 'focused_lower_row_separation', 'focused_south_support_side',
       'focused_first_contact_visit_count', 'focused_all_gap_sharing', 'focused_north_edge_history']
for f in inh + ['focused']:
    a, b = files_in(f + '/'), files_in(f + '_run/')
    note(len(a) == 5 and b == ['end.txt', 'focused_run_output.txt', 'start.txt'] and not subfolders(f + '/'),
         f'0b entries 2 and 3: {f}/ {len(a)} files; {f}_run/ {b}')
note(files_in('repository_build_run/') == ['build_output.txt', 'end.txt', 'start.txt'],
     f'0b entry 4: repository_build_run/ {files_in("repository_build_run/")}')
nan = [p for p in ev if p.startswith('nanoda/')]
note('nanoda/README.md' in nan, f'0b entry 5: nanoda/ {len(nan)} files, subfolders {subfolders("nanoda/")}')
sub = [p for p in ev if p.startswith('subagent/')]
subs = subfolders('subagent/')
note(len(sub) == 334 and files_in('subagent/') == [] and subs == ['controls', 'logs', 'phase1', 'phase2', 'phase2d',
     'phase4', 'phase5', 'runs_of_record'], f'0b entry 6: subagent/ {len(sub)} files, {len(files_in("subagent/"))} '
     f'at its top, subfolders {subs}: ' + ', '.join(f'{s} {sum(1 for p in sub if p.startswith("subagent/" + s + "/"))}'
                                                   for s in subs))
smap = []
with open(f'{A}/stage_map_2.tsv', encoding='utf-8') as h:
    for l in h:
        if l.strip():
            smap.append(l.rstrip('\n').split('\t'))
sub_rows = [(d, s) for d, s in smap if d.startswith(EVR + '/subagent/')]
note(len(sub_rows) == 334 and all(s.startswith(A + '/') for d, s in sub_rows) and
     {d[len(EVR) + 1:] for d, s in sub_rows} == set(sub),
     f'0b entry 6: my staging map has {len(sub_rows)} rows under subagent/, every source under my scratch folder, '
     f'the same set as the placed folder')
for n in LOGS:
    with open(f'{EV}/subagent/logs/{n}', 'rb') as h:
        cp = h.read()
    with open(f'{A}/{n}', 'rb') as h:
        mine = h.read()
    last = cp.decode('utf-8', errors='replace').rstrip('\n').split('\n')[-1]
    note(mine.startswith(cp), f'0b entry 6: subagent/logs/{n}: {len(cp)} bytes, a byte prefix of my log; it ends '
         f'with: {last[:120]!r}')
orch = [p for p in ev if p.startswith('orchestrator_checks/')]
out.append(f'0b entry 7: orchestrator_checks/ {len(orch)} files, subfolders {subfolders("orchestrator_checks/")}')
ptop = files_in('process/')
first = {'orchestrator_clock.txt', 'my_failures.txt', 'messages_to_subagent.txt', 'orchestrator_transcript_audits.txt',
         'commit_message.txt'} | {f for f in ptop if f.startswith('subagent_handback_')}
others = [f for f in ptop if f not in first]
templates = [f for f in others if 'template' in f or 'with_keys' in f]
scripts = [f for f in others if f.endswith('.py') or f.endswith('.sh.txt')]
rest = sorted(set(others) - set(templates) - set(scripts))
out.append(f'0b entry 8: process/ top {len(ptop)} files: {len(first & set(ptop))} of the first sentence\'s kinds '
           f'(hand-back bodies {sum(1 for f in ptop if f.startswith("subagent_handback_"))}); others {len(others)}: '
           f'scripts {len(scripts)}, templates {len(templates)} {templates}, remaining {rest}')
out.append(f'0b entry 8: process/ subfolders {subfolders("process/")}')
out.append(f'0b entry 8: process/briefs/ top {len(files_in("process/briefs/"))}: {files_in("process/briefs/")}')
for s in subfolders('process/briefs/'):
    out.append(f'   process/briefs/{s}/ {len(files_in("process/briefs/" + s + "/"))}: '
               f'{files_in("process/briefs/" + s + "/")}')
for s in subfolders('process/'):
    if s.startswith('subagent_'):
        out.append(f'   process/{s}/ {files_in("process/" + s + "/")}')
for c in ['process/subagent_handback_phase10_commit_attempt_5.txt', 'process/briefs/commit_attempt_5/commit_message.txt',
          'process/subagent_staging/stage_map.tsv', 'process/subagent_staging/left_out.txt', 'process/my_failures.txt']:
    note(f'{EVR}/{c}' in pset, f'0b: cited file in the list: {EVR}/{c}')

# ---- 0c: the placed tree
same = sum(1 for d, s in smap if os.path.isfile(f'{WT}/{d}') and not os.path.islink(f'{WT}/{d}')
           and sha(f'{WT}/{d}') == sha(f'{A}/stage_2/place/{d}'))
note(same == len(smap) == 418, f'0c: my staged files in place and identical to the staging tree: {same} of {len(smap)}')
note(sha(f'{WT}/{REPORT}') == sha(f'{A}/final/main_text_v2.md'), '0c: the report byte-identical to the second version')
for p, d in FROZEN.items():
    note(sha(f'{WT}/{p}') == d, f'0c: frozen digest of {p}')
for p, (d, n) in SIX.items():
    note(sha(f'{WT}/{p}') == d and nlines(f'{WT}/{p}') == n, f'0c: digest and {n} lines of {p}')
for a, b in [('MANIFEST.txt', 'stage_2/MANIFEST.txt'), ('stage_map.tsv', 'stage_map_2.tsv'),
             ('left_out.txt', 'stage_2/left_out.txt')]:
    note(sha(f'{EV}/process/subagent_staging/{a}') == sha(f'{A}/{b}'),
         f'0c: {EVR}/process/subagent_staging/{a} identical to {A}/{b}')
for folder, mine4 in ATTEMPTS.items():
    present = sorted(os.listdir(folder))
    for n in mine4:
        note(n in present and sha(f'{folder}/{n}') == sha(f'{A}/{n}'), f'0c: copy of {n} identical to {A}/{n}')
    for n in LOGS:
        if n not in present:
            note(False, f'0c: copy of {n} missing in {folder}')
            continue
        with open(f'{folder}/{n}', 'rb') as h:
            cp = h.read()
        with open(f'{A}/{n}', 'rb') as h:
            mine = h.read()
        rest = mine[len(cp):].decode('utf-8', errors='replace').split('\n')[0]
        last = cp.decode('utf-8', errors='replace').rstrip('\n').split('\n')[-1]
        note(mine.startswith(cp), f'0c: {os.path.basename(folder)}/{n}: {len(cp)} bytes, a byte prefix of my log '
             f'({len(mine)} bytes now): {mine.startswith(cp)}; it ends with: {last[:70]!r}; my next line: '
             f'{rest[:50]!r}')
ev_files, ev_dirs, links, modes, suffix = [], 0, [], [], []
for root, dirs, files in os.walk(EV):
    for d in dirs:
        ev_dirs += 1
        if os.path.islink(os.path.join(root, d)):
            links.append(os.path.join(root, d))
    for f in files:
        p = os.path.join(root, f)
        st = os.lstat(p)
        rel = os.path.relpath(p, WT)
        if stat.S_ISLNK(st.st_mode):
            links.append(rel)
            continue
        ev_files.append(rel)
        if stat.S_IMODE(st.st_mode) != 0o644:
            modes.append(rel)
        if rel.endswith(('.lean', '.olean', '.ilean', '.ndjson')):
            suffix.append(rel)
note(len(ev_files) == 799, f'0c: files under EV: {len(ev_files)}; directories under EV (EV itself not counted): '
     f'{ev_dirs}')
note(not links, f'0c: links under EV: {links if links else "none"}')
note(not modes, f'0c: modes other than 644 under EV: {modes if modes else "none"}')
note(not suffix, f'0c: forbidden suffixes under EV: {suffix if suffix else "none"}')
with open(f'{EV}/MANIFEST.sha256', encoding='utf-8') as h:
    man_lines = [l.rstrip('\n') for l in h if l.strip()]
man_paths, man_ok = [], 0
for l in man_lines:
    m = re.match(r'^([0-9a-f]{64})\s+(\d+)\s+(.+)$', l)
    if not m:
        bad.append(f'manifest line not parsed: {l[:120]!r}')
        continue
    d, size, rel = m.group(1), int(m.group(2)), m.group(3)
    full = f'{WT}/{rel}'
    man_paths.append(rel)
    if os.path.isfile(full) and sha(full) == d and os.path.getsize(full) == size:
        man_ok += 1
note(man_ok == len(man_lines) == 807, f'0c: manifest lines matching sha256 and size of their file: {man_ok} of '
     f'{len(man_lines)}')
expected = set(ev_files) - {f'{EVR}/MANIFEST.sha256'}
expected |= {REPORT, RECORD} | set(MODULES) | set(DRIVER)
note(set(man_paths) == expected and len(man_paths) == len(set(man_paths)),
     f'0c: manifest names exactly the files of EV but itself plus the report, the record, the two modules and the five '
     f'driver files ({len(set(man_paths))} names, {len(expected)} expected; missing '
     f'{sorted(expected - set(man_paths))[:5]}, extra {sorted(set(man_paths) - expected)[:5]})')

# ---- 0d: the inputs
note(sha(f'{INC}/commit_message.txt') == sha(f'{EV}/process/commit_message.txt'),
     '0d: the commit message input byte-identical to the placed one')
note(len(plist) == 808, f'0d: the list has {len(plist)} lines')
note(plist == sorted(plist, key=lambda s: s.encode('utf-8')), '0d: the list is sorted bytewise')
note(len(pset) == len(plist), '0d: no duplicate in the list')
allowed = {REPORT, RECORD} | set(MODULES) | set(DRIVER)
odd = [p for p in plist if p not in allowed and not p.startswith(EVR + '/')]
note(not odd, f'0d: every path is the record, the report, a module, a driver file or under EV: '
     f'{odd if odd else "yes"}')
notreg = [p for p in plist if os.path.islink(f'{WT}/{p}') or not os.path.isfile(f'{WT}/{p}')]
note(not notreg, f'0d: every path a regular file and no link: {notreg if notreg else "yes"}')
with open(ls_path, encoding='utf-8') as h:
    lsr = h.read()
ls = lsr.split('\n')
if lsr.endswith('\n'):
    ls.pop()
note(sorted(ls, key=lambda s: s.encode('utf-8')) == plist,
     f'0d: the list equals the untracked files of the five locations ({len(ls)} printed by git ls-files --others; '
     f'only in the list: {sorted(pset - set(ls))[:5]}; only in the output: {sorted(set(ls) - pset)[:5]})')
note(set(ev_files) == {p for p in plist if p.startswith(EVR + '/')}, '0d: the list holds exactly the files of EV')

out.append(f'RESULT: {len(bad)} failing checks')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
