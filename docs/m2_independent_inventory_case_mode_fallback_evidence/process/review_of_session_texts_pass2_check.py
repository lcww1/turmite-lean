"""review_of_session_texts_pass2_check.py -- Phase 6 step 2: the mechanical part of my second reading of the session's
second versions, IN6/texts/evidence_README.md and IN6/texts/commit_message.txt. Read only (one read-only git log).
Writes A/review_of_session_texts_pass2_check_output.txt (mode 'x'); prints only counts and the lines that need a
judgement. ASCII (the README's ellipsis is matched as the escape u2026). Parts:
 (A) every name the README gives between backticks, as a file or a folder, against the session's staging manifest
     (ST/MANIFEST.txt), my final map A/last_map.tsv, my pending list A/last_map_pending_final.txt and the fourteen
     files of EV; a repository path outside EV in the repository; anything else listed as not a file name;
 (B) every folder of the two trees: named in the README in backticks (its last component or its path);
 (C) every number of both texts (digits outside backticks; the number words listed with their context), each digit
     with its source where this script has one, several recomputed from the files: the 74 driver outputs (70 V7,
     4 agreement lines), the 19 state diffs, the scan lines of the good-fixture runs (8 files), the session's 80 + 88
     + 88 fault-sample runs;
 (D) the commit message's last three lines against the attribution lines of the six newest commits.
Usage: python3 -I review_of_session_texts_pass2_check.py"""
import os, re, subprocess

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN4 = os.path.join(SP, 'iif_inputs_phase4')
IN6 = os.path.join(SP, 'iif_inputs_phase6')
ST = os.path.join(SP, 'iif_stage_1')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
ELL = '…'
OUT = open(os.path.join(A, 'review_of_session_texts_pass2_check_output.txt'), 'x', encoding='utf-8')


def say(s='', show=False):
    OUT.write(s + '\n')
    if show:
        print(s)


def read(path):
    return open(path, encoding='utf-8').read()


readme = read(os.path.join(IN6, 'texts', 'evidence_README.md'))
commit = read(os.path.join(IN6, 'texts', 'commit_message.txt'))


def rel(p):
    return p[len(EVR) + 1:] if p.startswith(EVR + '/') else None


mine = [l.split('\t')[0] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l]
mine_src = dict(tuple(l.split('\t')) for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l)
theirs = [l.split()[2] for l in read(os.path.join(ST, 'MANIFEST.txt')).split('\n') if l.strip()]
pending = []
for line in read(os.path.join(A, 'last_map_pending_final.txt')).split('\n')[1:]:
    if not line:
        continue
    head = line.split('  -- ')[0]
    first = head.split(' ')[0].rstrip(',')
    base = first.rstrip('/') if first.endswith('/') else os.path.dirname(first)
    pending.append(first)
    for extra in re.findall(r'(?:, | and )([\w.]+\.(?:txt|py|tsv))', head):
        pending.append(base + '/' + extra)
ev14 = [EVR + '/' + n for n in sorted(os.listdir(os.path.join(REPO, EVR)))]
SETS = [('session manifest', theirs), ('my map', mine), ('my pending list', pending), ('EV now', ev14)]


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


say('review_of_session_texts_pass2_check.py', True)
say(f'  the session manifest: {len(theirs)} paths; my map: {len(mine)}; my pending list: {len(pending)} entries; '
    f'EV now: {len(ev14)}', True)

say('(A) the README\'s backticked names')
seen, notfile, found, absent = [], [], 0, []
for tok in re.findall(r'`([^`]+)`', readme):
    if tok in seen:
        continue
    seen.append(tok)
    pathlike = ('/' in tok or re.search(r'[\w' + ELL + r']\.(txt|md|py|sh|json|tsv|sha256|diff|lean)$', tok)) \
        and ' ' not in tok and not tok.startswith('#')
    if not pathlike:
        notfile.append(tok)
        continue
    hits = [(name, matches(tok, paths)) for name, paths in SETS]
    hits = [(name, h) for name, h in hits if h]
    in_repo = os.path.exists(os.path.join(REPO, tok.rstrip('/'))) and not tok.startswith(('process/', 'regression/',
                                                                                          'orchestrator_checks/'))
    if hits:
        found += 1
        say(f'  found   {tok}  in ' + '; '.join(f'{n} ({len(h)}: {rel(h[0]) or h[0]}{" ..." if len(h) > 1 else ""})'
                                              for n, h in hits))
    elif in_repo:
        found += 1
        say(f'  found   {tok}  in the repository (outside the trees)')
    else:
        absent.append(tok)
        say(f'  ABSENT  {tok}', True)
say(f'  (A) names looked up as files or folders: {found + len(absent)}; found {found}; absent {len(absent)}: {absent}', True)
say(f'  (A) not file or folder names ({len(notfile)}): {notfile}', True)

say('(B) every folder of the two trees, and whether the README names it in backticks')
folders = set()
for p in mine + theirs:
    r = rel(p)
    if r is None:
        continue
    d = os.path.dirname(r)
    while d:
        folders.add(d)
        d = os.path.dirname(d)
ticks = set(re.findall(r'`([^`]+)`', readme))
unnamed = []
for f in sorted(folders):
    last = f.split('/')[-1]
    named = [t for t in ticks if t.rstrip('/') in (f, last) or t.rstrip('/').endswith('/' + last)]
    say(f'  {"named    " if named else "NOT NAMED"} {f}/ {sorted(named)}', not named)
    if not named:
        unnamed.append(f)
say(f'  (B) folders: {len(folders)}; not named in backticks: {unnamed}', True)

say('(C) the numbers of both texts')
drv = [s for d, s in mine_src.items() if '/regression/audit/driver_runs/' in d]
first = [open(os.path.join(SP, s), encoding='utf-8', errors='replace').readline() for s in drv]
n_v7 = sum(1 for l in first if ': error: V7:' in l)
n_ok = sum(1 for l in first if l.startswith('Independent kernel inventory:'))
n_states = sum(1 for d in mine if '/regression/audit/states/' in d)
scan8 = [os.path.basename(p) for p in (os.path.join(A, 'w2', 'logs', '20261129T152753Z_full_R-all.txt'),
                                       os.path.join(A, 'w3', 'logs', '20261129T171157Z_full_R-all.txt'))
         if 'Proof-source scan passed for 8 plateau terminal-sliding' in read(p)]
sf = read(os.path.join(IN4, 'session_figures.txt'))
fs = [int(x) for x in re.findall(r'\((?:the first version: |the second version in scratch: |the PLACED verifier, 18:11:19: )(\d+) runs', sf)]
say(f'  recomputed: driver_runs {len(drv)} (V7 {n_v7}, agreement {n_ok}); state diffs {n_states}; good-fixture runs with '
    f'the scan line for 8 files: {scan8}; the session\'s fault-sample runs {fs} = {sum(fs)}', True)
SRC = {
    '77': ('tree_state_r5.txt', r'77\t38\tscripts/verify_parity\.sh'), '38': ('tree_state_r5.txt', r'77\t38\t'),
    '368': ('tree_state_r5.txt', r'KernelReference\.lean 368'),
    '7,682': ('../iif_inputs_phase4/session_figures.txt', r'7,682 tracked'),
    '7,001': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '107': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '1,514': ('../iif_inputs_phase4/session_figures.txt', r"author's 1,514 untracked"),
    '96': ('production_run_output.txt', r'Independent kernel inventory: 96 plateau'),
    '112': ('w3/logs/20261129T170720Z_stageall.txt', r'\b112\b'),
    '42': ('w3/logs/20261129T174114Z_evidence.txt', r'\b42\b'),
    '762': ('guard_summary_r2.txt', r'each of the 762 runs'), '758': ('guard_summary_r2.txt', r'each of the 758 runs'),
    '750': ('guard_summary_v1.txt', r'each of the 750 runs'), '746': ('guard_summary_v1.txt', r'each of the 746 runs'),
    '36': ('after_run_checks_output_2.txt', r'\b36\b'), '28': ('after_run_checks_output_2.txt', r'\b28\b'),
}
COMPUTED = {'74': (len(drv) == 74, 'driver runs'), '70': (n_v7 == 70, 'V7'), '4': (n_ok == 4, 'agreement'),
            '19': (n_states == 19, 'diffs'), '8': (len(scan8) == 2, 'files'), '256': (sum(fs) == 256, 'runs')}
for name, txt in (('README', readme), ('commit message', commit)):
    plain = re.sub(r'`[^`]*`', ' ', txt)
    plain = re.sub(r'\b(lean/m2-[\w-]+|docs/[\w./-]+|scripts/[\w./-]+|ccf81af0\w*)', ' ', plain)
    say(f'  -- {name}: digits', True)
    for m in re.finditer(r'(?<![\w.+-])(\d{4}-\d{2}-\d{2}|\d[\d,]*(?:\.\d+)?)(?![\w])', plain):
        n = m.group(1).rstrip(',.')
        ctx = ' '.join(plain[max(0, m.start() - 45):m.end() + 30].split())
        if n in ('5.5', '5.2'):
            status = 'model name (D)'
        elif n == '2026-11-29':
            status = 'the date (the branch name; the record header "Issued 2026-11-29")'
        elif n in SRC:
            status = ('ok  ' if re.search(SRC[n][1], read(os.path.join(A, SRC[n][0]))) else 'FAIL') + ' ' + SRC[n][0]
        elif n in COMPUTED and COMPUTED[n][1] in ctx:
            status = ('ok  ' if COMPUTED[n][0] else 'FAIL') + ' recomputed above'
        else:
            status = 'LABEL OR NO SOURCE'
        say(f'    {n:>10}  {status}  | ...{ctx}...', status.startswith(('FAIL', 'LABEL')))
    words = re.findall(r'\b(one|two|three|four|five|six|seven|eight|nine|ten|twelve|fourteen|once|twice|ONE|One|Two|Three)\b', plain)
    say(f'  -- {name}: number words: {len(words)} (listed in the output file with context)', True)
    for m in re.finditer(r'\b(one|two|three|four|five|six|seven|eight|nine|ten|twelve|fourteen|once|twice|ONE|One|Two|Three)\b', plain):
        say(f'    {m.group(1):>8}  | ...{" ".join(plain[max(0, m.start() - 45):m.end() + 45].split())}...')

say('(D) the commit message\'s last three lines against the six newest commits')
last3 = [l for l in commit.split('\n') if l.strip()][-3:]
log = subprocess.run(['git', '-C', REPO, 'log', '-n', '6', '--format=%h%x09%B%x00'], capture_output=True, text=True,
                     check=True).stdout
same = 0
for entry in log.split('\x00'):
    entry = entry.strip()
    if entry:
        attr = [l for l in entry.split('\n') if l.startswith(('Attribution:', 'Co-Authored-By:'))]
        same += attr == last3
say(f'  (D) the six newest commits end with the same three lines: {same} of 6', True)
OUT.close()
