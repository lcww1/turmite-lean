"""check_of_session_texts_final_check.py -- Phase 7 step 1: the mechanical part of my check of the session's third README
(IN7/texts/evidence_README.md) and of its unchanged commit message (IN7/texts/commit_message.txt). Read only (one
read-only git log). Writes A/check_of_session_texts_final_check_output.txt (mode 'x'); prints counts and the lines that
need a judgement. ASCII (the README's ellipsis is matched as the escape u2026). Parts:
 (A) every name the README gives between backticks, as a file or a folder: in the session's manifest
     (SP/iif_stage_2/MANIFEST.txt), in my final map as step 4 will build it (A/last_map.tsv with the report row from the
     fourth version, plus the rows listed in PLANNED below), among the fourteen files of EV, or in the repository; a
     name that only an act of this phase creates (PLANNED_LATER) is listed as such;
 (B) every folder of the two trees: named in the README in backticks (its last component or its path);
 (C) every number of the README in digits with its source (several recomputed from the files); labels listed;
 (D) the commit message: byte-identical to the second version read in Phase 6 (IN6/texts/commit_message.txt); its last
     three lines as in the six newest commits;
 (E) the four answers: P2-1, P2-2 and P2-4 in the words adopted, with the facts they state (the report's fourth version
     quotes items 0 to 10 from PR/briefs/my_failures_to_phase5.txt; the two lists in the manifest with their sources;
     the session's state checks after Phases 1 to 6 in the manifest); P2-3 by my tree (the fourth version's check among
     the PLANNED rows of scripts_and_checks/, not in text_versions/).
Usage: python3 -I check_of_session_texts_final_check.py"""
import os, re, subprocess

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN4 = os.path.join(SP, 'iif_inputs_phase4')
IN5 = os.path.join(SP, 'iif_inputs_phase5')
IN6 = os.path.join(SP, 'iif_inputs_phase6')
IN7 = os.path.join(SP, 'iif_inputs_phase7')
ST = os.path.join(SP, 'iif_stage_2')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
ELL = '…'
OUT = open(os.path.join(A, 'check_of_session_texts_final_check_output.txt'), 'x', encoding='utf-8')
RES = []
PLANNED = [EVR + '/' + p for p in (
    'process/text_versions/main_text_v4.md', 'process/text_versions/main_text_v4_counts.txt',
    'process/text_versions/main_text_v3_to_v4_diff.txt', 'process/text_versions/changes_main_v3_to_v4.txt',
    'process/text_versions/count_words_r6.py',
    'process/subagent/scripts_and_checks/main_text_v4_check.py',
    'process/subagent/scripts_and_checks/main_text_v4_check_output.txt',
    'process/subagent/scripts_and_checks/last_map_final_check_output.txt',
    'process/subagent/scripts_and_checks/make_tree_p7.py', 'process/subagent/scripts_and_checks/check_tree_p7.py',
    'process/subagent/scripts_and_checks/check_tree_p7_output.txt', 'process/subagent/last_map_final.tsv',
    'process/subagent/state/status_r5_step4.txt', 'process/subagent/state/status_r6_step0.txt',
    'process/subagent/state/status_r6_final.txt', 'process/subagent/state/status_r7_step0.txt',
    'process/subagent/handbacks/handback5_final.txt', 'process/subagent/handbacks/handback6_final.txt',
    'process/review_of_session_texts_pass2.txt', 'process/review_of_session_texts_pass2_check.py',
    'process/review_of_session_texts_pass2_check_output.txt', 'process/check_of_session_texts_final.txt',
    'process/check_of_session_texts_final_check.py', 'process/check_of_session_texts_final_check_output.txt',
    'process/failures_and_reruns.txt', 'process/make_failures_and_reruns.py')] + \
    [f'{EVR}/process/subagent/logs/{k}_r{n}.txt' for n in (5, 6, 7) for k in ('clock', 'conduct', 'failures', 'steps_log')]
PLANNED_LATER = [EVR + '/process/inventory.txt']


def say(s='', show=False):
    OUT.write(s + '\n')
    if show:
        print(s)


def check(ok, what):
    RES.append(ok)
    say(('ok   ' if ok else 'FAIL ') + what, not ok)


def read(path):
    return open(path, encoding='utf-8').read()


def norm(s):
    return ' '.join(s.split())


def rel(p):
    return p[len(EVR) + 1:] if p.startswith(EVR + '/') else None


readme = read(os.path.join(IN7, 'texts', 'evidence_README.md'))
nreadme = norm(readme)
commit_b = open(os.path.join(IN7, 'texts', 'commit_message.txt'), 'rb').read()
commit = commit_b.decode('utf-8')
manifest = [l.split() for l in read(os.path.join(ST, 'MANIFEST.txt')).split('\n') if l.strip()]
theirs = [f[2] for f in manifest]
their_src = {f[2]: f[4] for f in manifest}
mine = [l.split('\t')[0] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l] + PLANNED
ev14 = [EVR + '/' + n for n in sorted(os.listdir(os.path.join(REPO, EVR)))]
SETS = [('session manifest', theirs), ('my final map', mine), ('EV now', ev14), ('later in this phase', PLANNED_LATER)]
say('check_of_session_texts_final_check.py', True)
say(f'  the session manifest: {len(theirs)}; my final map as step 4 will build it: {len(mine)} '
    f'({len(PLANNED)} planned rows); EV now: {len(ev14)}', True)


def matches(tok, paths):
    folder = tok.endswith('/')
    t = tok.rstrip('/')
    rx = re.compile('(^|/)' + '.*'.join(re.escape(x) for x in t.split(ELL)) + ('(/|$)' if folder else '$'))
    out = []
    for p in paths:
        r = rel(p)
        for cand in ([r] if r is not None else []) + [p]:
            if rx.search(cand.rstrip('/')) or (folder and rx.search(cand)):
                out.append(p)
                break
    return out


say('(A) the README\'s backticked names')
seen, notfile, found, absent, later = [], [], 0, [], []
for tok in re.findall(r'`([^`]+)`', readme):
    if tok in seen:
        continue
    seen.append(tok)
    pathlike = ('/' in tok or re.search(r'[\w' + ELL + r']\.(txt|md|py|sh|json|tsv|sha256|diff|lean)$', tok)) \
        and ' ' not in tok and not tok.startswith('#')
    if not pathlike:
        notfile.append(tok)
        continue
    hits = [(n, matches(tok, p)) for n, p in SETS]
    hits = [(n, h) for n, h in hits if h]
    in_repo = os.path.exists(os.path.join(REPO, tok.rstrip('/'))) and not tok.startswith(('process/', 'regression/',
                                                                                          'orchestrator_checks/'))
    if hits:
        found += 1
        if all(n == 'later in this phase' for n, h in hits):
            later.append(tok)
        say(f'  found   {tok}  in ' + '; '.join(f'{n} ({len(h)})' for n, h in hits))
    elif in_repo:
        found += 1
        say(f'  found   {tok}  in the repository')
    else:
        absent.append(tok)
        say(f'  ABSENT  {tok}', True)
say(f'  (A) names looked up as files or folders: {found + len(absent)}; found {found} (of them only by an act later in '
    f'this phase: {later}); absent {len(absent)}: {absent}', True)
say(f'  (A) not file or folder names ({len(notfile)}): {notfile}', True)

say('(B) every folder of the two trees')
folders = set()
for p in mine + theirs:
    r = rel(p)
    d = os.path.dirname(r) if r else ''
    while d:
        folders.add(d)
        d = os.path.dirname(d)
ticks = set(re.findall(r'`([^`]+)`', readme))
unnamed = [f for f in sorted(folders) if not [t for t in ticks if t.rstrip('/') in (f, f.split('/')[-1])
                                              or t.rstrip('/').endswith('/' + f.split('/')[-1])]]
for f in sorted(folders):
    say(f'  {"NOT NAMED" if f in unnamed else "named    "} {f}/')
say(f'  (B) folders: {len(folders)}; not named in backticks: {unnamed}', True)

say('(C) the numbers of the README')
drv = [l.split('\t')[1] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if '/regression/audit/driver_runs/' in l]
first = [open(os.path.join(SP, s), encoding='utf-8', errors='replace').readline() for s in drv]
n_v7, n_ok = sum(': error: V7:' in l for l in first), sum(l.startswith('Independent kernel inventory:') for l in first)
n_states = sum('/regression/audit/states/' in d for d in mine)
scan8 = sum('Proof-source scan passed for 8 plateau terminal-sliding' in read(p) for p in (
    os.path.join(A, 'w2', 'logs', '20261129T152753Z_full_R-all.txt'), os.path.join(A, 'w3', 'logs', '20261129T171157Z_full_R-all.txt')))
SRC = {
    '77': ('tree_state_r5.txt', r'77\t38\tscripts/verify_parity\.sh'), '38': ('tree_state_r5.txt', r'77\t38\t'),
    '368': ('tree_state_r5.txt', r'KernelReference\.lean 368'),
    '7,682': ('../iif_inputs_phase4/session_figures.txt', r'7,682 tracked'),
    '7,001': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '107': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '1,514': ('../iif_inputs_phase4/session_figures.txt', r"author's 1,514 untracked"),
    '96': ('production_run_output.txt', r'Independent kernel inventory: 96 plateau'),
    '762': ('guard_summary_r2.txt', r'each of the 762 runs'), '758': ('guard_summary_r2.txt', r'each of the 758 runs'),
    '750': ('guard_summary_v1.txt', r'each of the 750 runs'), '746': ('guard_summary_v1.txt', r'each of the 746 runs'),
}
COMPUTED = {'74': (len(drv) == 74, 'driver runs'), '70': (n_v7 == 70, 'V7'), '4': (n_ok == 4, 'agreement'),
            '19': (n_states == 19, 'diffs'), '8': (scan8 == 2, 'files')}
plain = re.sub(r'`[^`]*`', ' ', readme)
plain = re.sub(r'\b(lean/m2-[\w-]+|docs/[\w./-]+|scripts/[\w./-]+|ccf81af0\w*)', ' ', plain)
for m in re.finditer(r'(?<![\w.+-])(\d{4}-\d{2}-\d{2}|\d[\d,]*(?:\.\d+)?)(?![\w])', plain):
    n = m.group(1).rstrip(',.')
    ctx = ' '.join(plain[max(0, m.start() - 45):m.end() + 30].split())
    if n in ('5.5', '5.2'):
        st = 'model name (D)'
    elif n == '2026-11-29':
        st = 'the date (the branch name; the record header)'
    elif n in SRC:
        st = ('ok  ' if re.search(SRC[n][1], read(os.path.join(A, SRC[n][0]))) else 'FAIL') + ' ' + SRC[n][0]
    elif n in COMPUTED and COMPUTED[n][1] in ctx:
        st = ('ok  ' if COMPUTED[n][0] else 'FAIL') + ' recomputed'
    else:
        st = 'LABEL'
    say(f'    {n:>10}  {st}  | ...{ctx}...', st.startswith(('FAIL', 'LABEL')))

say('(D) the commit message')
check(commit_b == open(os.path.join(IN6, 'texts', 'commit_message.txt'), 'rb').read(),
      'IN7/texts/commit_message.txt is byte-identical to IN6/texts/commit_message.txt (read in Phase 6)')
last3 = [l for l in commit.split('\n') if l.strip()][-3:]
log = subprocess.run(['git', '-C', REPO, 'log', '-n', '6', '--format=%h%x09%B%x00'], capture_output=True, text=True,
                     check=True).stdout
same = sum([l for l in e.split('\n') if l.startswith(('Attribution:', 'Co-Authored-By:'))] == last3
           for e in log.split('\x00') if e.strip())
check(same == 6, f'its last three lines close the six newest commits ({same} of 6)')

say('(E) the four answers')
check(norm('After each phase before the commit it audited the subagent\'s record by script') in nreadme, 'P2-2 in the adopted words')
check(norm('the scripts that made and checked its maps, with the outputs of the checks') in nreadme, 'P2-4 in the adopted words')
p21 = norm('The report quotes the session\'s failures, items 0 to 10, from `process/briefs/my_failures_to_phase5.txt`, '
           'the list that stood when the report\'s third version was frozen (the fourth changed two sentences of its '
           'section 1 only); the later items are in `process/briefs/my_failures_to_phase7.txt`, the session\'s last list '
           'before the commit')
check(p21 in nreadme, 'P2-1 in the adopted words')
v4 = read(os.path.join(A, 'main_text_v4.md'))
items = re.findall(r'^- (\d+): ', v4[v4.index("**The session's failures**"):], re.M)
check('quoted by item from `PR/briefs/my_failures_to_phase5.txt`' in v4 and items == [str(i) for i in range(11)],
      f'the report\'s fourth version quotes items {items[0]} to {items[-1]} from PR/briefs/my_failures_to_phase5.txt')
d = read(os.path.join(A, 'main_text_v3_to_v4_diff.txt'))
removed = [l for l in d.split('\n') if l.startswith('-') and not l.startswith('---')]
v3lines = read(os.path.join(A, 'main_text_v3.md')).split('\n')
s1 = next(i for i, l in enumerate(v3lines, 1) if l.startswith('## 1 '))
s2 = next(i for i, l in enumerate(v3lines, 1) if l.startswith('## 2 '))
starts = [int(x) for x in re.findall(r'^@@ -(\d+)', d, re.M)]
check(len(removed) == 3 and all(('## ' not in l) for l in removed) and len(starts) == 2 and all(s1 < s < s2 for s in starts),
      f'the fourth version changed two sentences of section 1 only ({len(removed)} removed lines; hunks at v3 lines '
      f'{starts}, section 1 = lines {s1} to {s2 - 1})')
p5 = EVR + '/process/briefs/my_failures_to_phase5.txt'
p7 = EVR + '/process/briefs/my_failures_to_phase7.txt'
check(their_src.get(p5) == 'SP/iif_inputs_phase5/my_failures.txt', f'{rel(p5)} <- {their_src.get(p5)}')
check(their_src.get(p7) == 'SP/iif_inputs_phase7/my_failures.txt', f'{rel(p7)} <- {their_src.get(p7)}')
mf5, mf7 = read(os.path.join(IN5, 'my_failures.txt')), read(os.path.join(IN7, 'my_failures.txt'))
check(re.findall(r'^(\d+)\. ', mf5, re.M)[-1] == '10' and re.findall(r'^(\d+)\. ', mf7, re.M)[-1] == '15',
      'the Phase 5 list ends with item 10, the Phase 7 list with item 15')
need = ['check_at_launch_output.txt'] + [f'check_after_phase{k}_output.txt' for k in range(1, 7)] + \
       ['check_before_final_placement_output.txt']
check(all(f'{EVR}/orchestrator_checks/{n}' in theirs for n in need),
      'the session\'s state checks: at the launch, after Phases 1 to 6 and before the final placement, in the manifest')
check(f'{EVR}/process/subagent/scripts_and_checks/main_text_v4_check.py' in PLANNED
      and not any('text_versions/main_text_v4_check' in p for p in PLANNED), 'P2-3: the fourth version\'s check in scripts_and_checks/')
say(f'RESULT: {sum(RES)} checks met, {len(RES) - sum(RES)} not met', True)
OUT.close()
