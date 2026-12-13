"""Second commit attempt, steps 0b (support), 0c and 0d (maker: the subagent). Read-only on the worktree; text
processing and hashing only; it starts no process. Usage: python3 -I c1_checks.py LSFILES_OUTPUT OUTFILE
LSFILES_OUTPUT is the output of the prescribed `git ls-files --others` command for the five locations, written to a
file under A by the command that runs this script. The figures are those of the second commit brief.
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
       EVR + '/README.md': ('8bdc5931fa09170a88daa79bd7d5c43c1f331db1fdfeb5814a76b98acc10213e', 310),
       EVR + '/nanoda/README.md': ('146cd5e1dee9790a395b762cb99c2441e309e934f4029193dfc5ec1af8e82b5d', 131),
       EVR + '/process/commit_message.txt': ('0bfbeacef8638332d1cc14e5e4e9b3a80f04b57272a1854273278ad822975df4', 333),
       EVR + '/process/my_failures.txt': ('6a87f3f2bc8b918da7b5f5fc4f1baa37e8b729d21ad658286b568d725953701e', 161),
       EVR + '/MANIFEST.sha256': ('66c09ea6a956bcfa3acb618a79732fb012e5a4b919252d3ce72fca6b50fc8e4a', 727)}
ATTEMPT1 = EV + '/process/subagent_files_of_commit_attempt_1'
MY_FOUR = ['c0_preflight.txt', 'c0_checks.py', 'c0_checks_out.txt', 'c0d_ls_files_others.txt']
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


# ---- the list of paths to stage
with open(f'{INC}/paths_to_stage.txt', encoding='utf-8') as h:
    raw = h.read()
plist = raw.split('\n')
if raw.endswith('\n'):
    plist.pop()
pset = set(plist)

# ---- 0b support: files cited by path in the new or changed sentences; the non-ASCII cited names of the report
cited = ['process/subagent_handback_phase6_commit_attempt_1.txt', 'process/briefs/commit_attempt_1/commit_message.txt',
         'orchestrator_checks/decl_cite_check_lvs_first_version_ascii_names_only.py',
         'orchestrator_checks/decl_cite_check_output_v2_first_run_ascii_names_only.txt',
         'orchestrator_checks/decl_cite_check_output_v1.txt', 'orchestrator_checks/check_subagent_stage_output.txt',
         'subagent/phase5/p5_log_text_audit_out.txt', 'process/my_failures.txt',
         'orchestrator_checks/extra_subagent_record_calls_naming_the_original_checkout_output.txt',
         'process/commit_message.txt', 'process/verify_commit_lvs.py', 'process/extract_commission_lvs.py',
         'process/briefs/session_figures_phase4.txt', 'nanoda/scripts/snapshot_vs_worktree_lvs.py',
         'nanoda/step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt',
         'nanoda/step_outputs/snapshot_vs_worktree_output_before_staging.txt']
folders = ['process/briefs/commit_attempt_1/', 'process/subagent_files_of_commit_attempt_1/', 'subagent/logs/',
           'process/briefs/phase5/']
for c in cited:
    note(f'{EVR}/{c}' in pset, f'0b: cited file in the list: {EVR}/{c}')
for f in folders:
    names = sorted(p[len(EVR) + 1 + len(f):] for p in plist if p.startswith(f'{EVR}/{f}'))
    note(len(names) > 0, f'0b: cited folder {EVR}/{f}: {len(names)} files of the list: {names}')
cpat = re.compile(r'`([^`\s]+)`\s*\(`([^`\s]+\.lean):(\d+)`\)')
with open(f'{A}/final/main_text_v2.md', encoding='utf-8') as h:
    rep = h.read()
nonascii = sorted({m.group(1) for m in cpat.finditer(rep) if not m.group(1).isascii()})
out.append(f'0b: cited names of the report with a non-ASCII character: {nonascii}')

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
present = sorted(os.listdir(ATTEMPT1))
out.append(f'0c: files in {ATTEMPT1}: {present}')
for n in MY_FOUR:
    note(n in present and sha(f'{ATTEMPT1}/{n}') == sha(f'{A}/{n}'), f'0c: attempt-1 copy of {n} identical to {A}/{n}')
for n in LOGS:
    if n not in present:
        note(False, f'0c: attempt-1 copy of {n} missing')
        continue
    with open(f'{ATTEMPT1}/{n}', 'rb') as h:
        cp = h.read()
    with open(f'{A}/{n}', 'rb') as h:
        mine = h.read()
    rest = mine[len(cp):].decode('utf-8', errors='replace').split('\n')[0]
    last = cp.decode('utf-8', errors='replace').rstrip('\n').split('\n')[-1]
    note(mine.startswith(cp), f'0c: attempt-1 copy of {n}: {len(cp)} bytes, a byte prefix of my log '
         f'({len(mine)} bytes now): {mine.startswith(cp)}; its last line: {last[:110]!r}; my next line after it: '
         f'{rest[:80]!r}')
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
note(len(ev_files) == 719, f'0c: files under EV: {len(ev_files)}; directories under EV (EV itself not counted): '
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
note(man_ok == len(man_lines) == 727, f'0c: manifest lines matching sha256 and size of their file: {man_ok} of '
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
note(len(plist) == 728, f'0d: the list has {len(plist)} lines')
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
