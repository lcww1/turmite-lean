"""Commit phase, steps 0b (support), 0c and 0d (maker: the subagent). Read-only on the worktree; text processing and
hashing only; it starts no process. Usage: python3 -I c0_checks.py LSFILES_OUTPUT OUTFILE
LSFILES_OUTPUT is the output of the prescribed `git ls-files --others` command for the five locations, written to a
file under A by the command that runs this script.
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
       EVR + '/README.md': ('b8011d591b7c6c3b68734b637a10987c29d2011c58f9d9339ca6d0aaf5fd4682', 284),
       EVR + '/nanoda/README.md': ('fbbcfb36c5a62dc2a2192408159187c766054487abba14e027ada2d3354e3bd7', 131),
       EVR + '/process/commit_message.txt': ('05066f996d5a4fc01944ac7eb75ceecfe18c69daa9408184ff9eb274f093f272', 313),
       EVR + '/process/my_failures.txt': ('4573caa84a24d08fc42bddebeeadc5a22e15a2726af2b61729936c9d7cfeaaf3', 136),
       EVR + '/MANIFEST.sha256': ('b7eea540f9e864ee44f256593179863da32989ddd2f8123ae8c747d9aa2674e0', 706)}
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


# ---- 0b support: citations of the report counted per line and over the joined text
with open(f'{A}/final/main_text_v2.md', encoding='utf-8') as h:
    rep_lines = h.read().split('\n')
cpat = re.compile(r'`([^`\s]+)`\s*\(`([^`\s]+\.lean):(\d+)`\)')
fence, per_line, kept = False, 0, []
for line in rep_lines:
    if line.startswith('```'):
        fence = not fence
        kept.append('')
        continue
    kept.append('' if fence else line)
    if not fence:
        per_line += len(cpat.findall(line))
joined = len(cpat.findall('\n'.join(kept)))
out.append(f'0b: citations `name` (`path.lean:N`) in the report: {joined} over the text, {per_line} counted line by '
           f'line')
for i in range(len(kept) - 1):
    for m in cpat.finditer(kept[i] + '\n' + kept[i + 1]):
        if m.start() < len(kept[i]) < m.end():
            out.append(f'   a citation across lines {i + 1} and {i + 2}: {m.group(0)!r}')

# ---- the list of paths to stage
with open(f'{INC}/paths_to_stage.txt', encoding='utf-8') as h:
    raw = h.read()
plist = raw.split('\n')
if raw.endswith('\n'):
    plist.pop()
pset = set(plist)

# ---- 0b support: files cited by path in the new or changed sentences
cited = ['orchestrator_checks/tracked_baseline_check_summary.txt', 'process/briefs/brief_phase5.md',
         'process/subagent_handback_phase5.txt', 'process/my_failures.txt',
         'orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt',
         'process/commit_message.txt', 'process/verify_commit_lvs.py', 'process/extract_commission_lvs.py',
         'process/orchestrator_transcript_audits.txt', 'process/briefs/session_figures_phase4.txt',
         'orchestrator_checks/frozen_eight.sha256', 'nanoda/step_outputs/s01_to_s08_run_of_record_output.txt',
         'subagent/phase1/inventory_out_2.txt', 'subagent/phase2/inventory_out_3.txt',
         'nanoda/step_outputs/snapshot_vs_worktree_output_before_staging.txt',
         'orchestrator_checks/driver_vs_model_output.txt']
folders = ['process/briefs/phase5/', 'subagent/phase4/', 'subagent/phase5/', 'nanoda/scripts/', 'nanoda/step_outputs/']
for c in cited:
    note(f'{EVR}/{c}' in pset, f'0b: cited file in the list: {EVR}/{c}')
for f in folders:
    n = sum(1 for p in plist if p.startswith(f'{EVR}/{f}'))
    note(n > 0, f'0b: cited folder {EVR}/{f}: {n} files of the list')
n_hb = sum(1 for p in plist if re.match(re.escape(EVR) + r'/process/subagent_handback_phase.*\.txt$', p))
out.append(f'0b: process/subagent_handback_phase*.txt in the list: {n_hb}')
scripts = sorted(p[len(EVR) + 1:] for p in plist if p.startswith(f'{EVR}/nanoda/scripts/'))
out.append(f'0b: nanoda/scripts/ in the list ({len(scripts)}): {scripts}')

# ---- 0c: the placed tree
smap = []
with open(f'{A}/stage_map_2.tsv', encoding='utf-8') as h:
    for l in h:
        if l.strip():
            smap.append(l.rstrip('\n').split('\t')[0])
same = sum(1 for r in smap if os.path.isfile(f'{WT}/{r}') and not os.path.islink(f'{WT}/{r}')
           and sha(f'{WT}/{r}') == sha(f'{A}/stage_2/place/{r}'))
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
out.append(f'0c: files under EV: {len(ev_files)}; directories under EV: {ev_dirs}')
note(not links, f'0c: links under EV: {links if links else "none"}')
note(not modes, f'0c: modes other than 644 under EV: {modes if modes else "none"}')
note(not suffix, f'0c: forbidden suffixes under EV: {suffix if suffix else "none"}')
man_path = f'{EV}/MANIFEST.sha256'
with open(man_path, encoding='utf-8') as h:
    man_lines = [l.rstrip('\n') for l in h if l.strip()]
out.append(f'0c: manifest first line: {man_lines[0][:150]!r}')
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
note(man_ok == len(man_lines) == 706, f'0c: manifest lines matching sha256 and size of their file: {man_ok} of '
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
note(len(plist) == 707, f'0d: the list has {len(plist)} lines')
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
note(set(ev_files) == {p for p in plist if p.startswith(EVR + '/')},
     '0d: the list holds exactly the files of EV')

out.append(f'RESULT: {len(bad)} failing checks')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
