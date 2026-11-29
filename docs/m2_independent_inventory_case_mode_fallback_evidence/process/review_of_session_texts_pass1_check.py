"""review_of_session_texts_pass1_check.py -- Phase 5 step 2: the mechanical part of my first reading of the session's
two texts, IN5/texts/evidence_README.md (to be EV/README.md) and IN5/texts/commit_message.txt. Read only (one
read-only git log). Writes A/review_of_session_texts_pass1_check_output.txt (mode 'x'). ASCII (the README's ellipsis
is matched as the escape u2026). Parts:
 (A) every name the README gives between backticks: looked up, as a file or a folder, in IN5/session_tree_list.txt,
     my final map A/last_map.tsv, my pending list A/last_map_pending_final.txt and the fourteen files of EV (a name
     matches a path that is it or ends in "/" + it; an ellipsis matches any run of characters); a repository path
     outside EV is looked up in the repository and in the two lists; anything else is listed as not a file name;
 (B) every folder of the two maps: covered when the README names it (its last component, or its path) in backticks;
 (C) every number in both texts (digits outside backticks, and the number words), with its context and, where this
     script has a source for it, the check of that source;
 (D) the commit message's last three lines, and the attribution lines of the six newest commits (git log).
Usage: python3 -I review_of_session_texts_pass1_check.py"""
import glob, os, re, subprocess

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN4 = os.path.join(SP, 'iif_inputs_phase4')
IN5 = os.path.join(SP, 'iif_inputs_phase5')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
ELL = '…'
OUT = open(os.path.join(A, 'review_of_session_texts_pass1_check_output.txt'), 'x', encoding='utf-8')


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def read(path):
    return open(path, encoding='utf-8').read()


readme = read(os.path.join(IN5, 'texts', 'evidence_README.md'))
commit = read(os.path.join(IN5, 'texts', 'commit_message.txt'))


def rel(p):
    return p[len(EVR) + 1:] if p.startswith(EVR + '/') else None


mine = [l.split('\t')[0] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l]
theirs = [l.split('  <-  ')[0] for l in read(os.path.join(IN5, 'session_tree_list.txt')).split('\n')
          if l and not l.startswith('#')]
pend_text = read(os.path.join(A, 'last_map_pending_final.txt'))
pending = []
for line in pend_text.split('\n')[1:]:
    if not line:
        continue
    head = line.split('  -- ')[0]
    first = head.split(' ')[0].rstrip(',')
    base = os.path.dirname(first) if not first.endswith('/') else first.rstrip('/')
    pending.append(first.rstrip('/') + ('/' if first.endswith('/') else ''))
    for extra in re.findall(r'(?:, | and )([\w.]+\.(?:txt|py|tsv))', head):
        pending.append(base + '/' + extra)
ev14 = [EVR + '/' + n for n in sorted(os.listdir(os.path.join(REPO, EVR)))]
SETS = [('session tree', theirs), ('my map', mine), ('my pending list', pending), ('EV now', ev14)]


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


say('review_of_session_texts_pass1_check.py')
say(f'  the session tree: {len(theirs)} paths; my map: {len(mine)}; my pending list: {len(pending)} entries; EV now: {len(ev14)}')

say('(A) the README\'s backticked names')
toks = re.findall(r'`([^`]+)`', readme)
seen, notfile, found_n, finding = [], [], 0, []
for tok in toks:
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
    repo_hit = os.path.exists(os.path.join(REPO, tok.rstrip('/'))) if not tok.startswith(('process/', 'regression/',
                                                                                         'orchestrator_checks/')) else False
    if hits:
        found_n += 1
        say(f'  found   {tok}  in ' + '; '.join(f'{name} ({len(h)}: {rel(h[0]) or h[0]}{" ..." if len(h) > 1 else ""})'
                                              for name, h in hits))
    elif repo_hit:
        found_n += 1
        say(f'  found   {tok}  in the repository (outside the maps)')
    else:
        finding.append(tok)
        say(f'  ABSENT  {tok}')
say(f'  names looked up as files or folders: {found_n + len(finding)}; found {found_n}; absent {len(finding)}: {finding}')
say(f'  not file or folder names ({len(notfile)}): {notfile}')

say('(B) every folder of the two maps, and whether the README names it in backticks')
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
uncovered = []
for f in sorted(folders):
    last = f.split('/')[-1]
    named = [t for t in ticks if t.rstrip('/') in (f, last) or t.rstrip('/').endswith('/' + last)]
    owner = ('mine' if any((rel(p) or '').startswith(f + '/') for p in mine) else '') + \
            (' the session\'s' if any((rel(p) or '').startswith(f + '/') for p in theirs) else '')
    if named:
        say(f'  named     {f}/  ({owner.strip()}) as {sorted(named)}')
    else:
        uncovered.append(f)
        say(f'  NOT NAMED {f}/  ({owner.strip()})')
say(f'  folders: {len(folders)}; not named in backticks: {uncovered}')

say('(C) the numbers of both texts')
WORDS = r'\b(one|two|three|four|five|six|seven|eight|nine|ten|twelve|fourteen|sixteen|once|twice|ONE|One|Two|Three)\b'
SRC = {
    '77': ('tree_state_r5.txt', r'77\t38\tscripts/verify_parity\.sh'),
    '38': ('tree_state_r5.txt', r'77\t38\tscripts/verify_parity\.sh'),
    '368': ('tree_state_r5.txt', r'KernelReference\.lean 368'),
    '7,682': ('../iif_inputs_phase4/session_figures.txt', r'7,682 tracked'),
    '7,001': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '107': ('../iif_inputs_phase4/session_figures.txt', r'7,001 tracked files of the 107'),
    '1,514': ('../iif_inputs_phase4/session_figures.txt', r"author's 1,514 untracked"),
    '96': ('production_run_output.txt', r'Independent kernel inventory: 96 plateau terminal-sliding declarations'),
    '112': ('w3/logs/20261129T170720Z_stageall.txt', r'\b112\b'),
    '42': ('w3/logs/20261129T174114Z_evidence.txt', r'\b42\b'),
    '762': ('guard_summary_r2.txt', r'each of the 762 runs'),
    '758': ('guard_summary_r2.txt', r'each of the 758 runs'),
    '750': ('guard_summary_v1.txt', r'each of the 750 runs'),
    '746': ('guard_summary_v1.txt', r'each of the 746 runs'),
    '36': ('after_run_checks_output_2.txt', r'\b36\b'),
    '28': ('after_run_checks_output_2.txt', r'\b28\b'),
    '2026-11-29': ('status_r5_step0.txt', None),
}
for name, txt in (('README', readme), ('commit message', commit)):
    plain = re.sub(r'`[^`]*`', ' ', txt)
    plain = re.sub(r'\b(lean/m2-[\w-]+|docs/[\w./-]+|scripts/[\w./-]+|ccf81af0\w*)', ' ', plain)
    nums = re.finditer(r'(?<![\w.+])(\d{4}-\d{2}-\d{2}|\d[\d,]*(?:\.\d+)?)(?![\w])', plain)
    say(f'  -- {name}: digits')
    for m in nums:
        n = m.group(1).rstrip(',.')
        ctx = ' '.join(plain[max(0, m.start() - 50):m.end() + 30].split())
        src = SRC.get(n)
        if n in ('5.5', '5.2'):
            status = 'model name (see D)'
        elif src and src[1] is None:
            status = 'the date: the branch name and the record header (Issued 2026-11-29)'
        elif src:
            body = read(os.path.join(A, src[0]))
            status = ('ok  ' if re.search(src[1], body) else 'FAIL') + f' {src[0]}'
        else:
            status = 'NO SOURCE IN THIS SCRIPT'
        say(f'    {n:>10}  {status}  | ...{ctx}...')
    say(f'  -- {name}: number words')
    for m in re.finditer(WORDS, plain):
        ctx = ' '.join(plain[max(0, m.start() - 45):m.end() + 45].split())
        say(f'    {m.group(1):>8}  | ...{ctx}...')

say('(D) the commit message\'s last three lines, and the attribution lines of the six newest commits')
last3 = [l for l in commit.split('\n') if l.strip()][-3:]
for l in last3:
    say('    message: ' + l)
log = subprocess.run(['git', '-C', REPO, 'log', '-n', '6', '--format=%h%x09%B%x00'], capture_output=True, text=True,
                     check=True).stdout
for entry in log.split('\x00'):
    entry = entry.strip()
    if not entry:
        continue
    h = entry.split('\t', 1)[0]
    attr = [l for l in entry.split('\n') if l.startswith(('Attribution:', 'Co-Authored-By:'))]
    same = attr == last3
    say(f'    {h}: {"the same three lines" if same else "DIFFERENT: " + repr(attr)}')
OUT.close()
