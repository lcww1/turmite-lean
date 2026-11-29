"""post_c2_check.py -- Phase 4, after the compaction C-2 (rule 14 of the first brief): the sentences of the frozen
draft A/main_text_v1.md that say who did, observed or decided something, checked against my logs, my outputs, my
Phase 3 map and the session's inputs. Read only. For each kind of claim it prints the lines that bear on it (cut at
200 characters) and checks mechanically: every time named in section 6 occurs in my logs; every fragment quoted from
the session's failure list occurs in IN4/my_failures.txt (whitespace normalised), with the item it stands in; every
cited evidence path is a destination of my Phase 3 map or, for OC/ and PR/briefs/, is named in
IN4/session_figures.txt. Writes A/post_c2_check_output.txt (mode 'x'). ASCII. Usage: python3 -I post_c2_check.py"""
import glob, os, re

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN2, IN3, IN4 = (os.path.join(SP, f'iif_inputs_phase{k}') for k in (2, 3, 4))
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
ABBR = {'EV': EV, 'OC': EV + '/orchestrator_checks', 'PR': EV + '/process', 'RA': EV + '/regression/audit',
        'RG': EV + '/regression/guard'}
OUT = open(os.path.join(A, 'post_c2_check_output.txt'), 'x', encoding='utf-8')
NOTMET = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def read(path):
    return open(path, encoding='utf-8', errors='replace').read() if os.path.isfile(path) else None


def cut(s, n=200):
    s = s.rstrip()
    return s if len(s) <= n else s[:n] + ' [...]'


def norm(s):
    return ' '.join(s.split())


text = read(os.path.join(A, 'main_text_v1.md'))
sec6 = text[text.index('## 6 Provenance'):]
LOGS = [os.path.basename(p) for p in sorted(glob.glob(os.path.join(A, '*.txt')))
        if re.match(r'(failures|conduct|clock|steps_log)(_r\d)?\.txt$', os.path.basename(p))]
say("post_c2_check.py -- A/main_text_v1.md against my logs, my outputs, my map and the session's inputs")
say(f'  my logs found: {LOGS}')

say('1. my failure and conduct logs: every non-empty line after the header')
for name in LOGS:
    if name.startswith(('failures', 'conduct')):
        say(f'  -- A/{name}')
        for l in read(os.path.join(A, name)).split('\n')[1:]:
            if l.strip():
                say('    ' + cut(l))

say('2. every time named in section 6, and where my logs hold it (at most three lines each)')
for t in sorted(set(re.findall(r'\d\d:\d\d:\d\d', sec6))):
    where = [f'{n}: {cut(l, 110)}' for n in LOGS for l in read(os.path.join(A, n)).split('\n') if t in l]
    if not where:
        NOTMET.append(f'time {t} of section 6 is in none of my logs')
    say(f'  {t}: {len(where)} line(s)')
    for w in where[:3]:
        say('      ' + w)

say("3. the session's failures: each fragment quoted in section 6, in IN4/my_failures.txt")
mfn = norm(read(os.path.join(IN4, 'my_failures.txt')))
sub = sec6[sec6.index("**The session's failures**"):sec6.index('**What is not claimed.**')]
for line in sub.split('\n'):
    m = re.match(r'- (\d+): ', line)
    if not m:
        continue
    for q in re.findall(r'"([^"]+)"', line):
        i = mfn.find(norm(q))
        n = mfn.count(norm(q))
        items = list(re.finditer(r'(?:^| )(\d{1,2})[.):] ', mfn[:i])) if i >= 0 else []
        item = items[-1].group(1) if items else '?'
        if n == 0:
            NOTMET.append(f'not verbatim in my_failures.txt: {q!r}')
        flag = 'ok  ' if n and item == m.group(1) else ('CHECK' if n else 'MISS')
        say(f'  {flag} report item {m.group(1)}, found {n}x, nearest item marker before it: {item}: {q!r}')
        if i >= 0:
            say(f'      ...{mfn[max(0, i - 120):i + len(norm(q)) + 10]}')

say("4. cited evidence paths: a destination of my Phase 3 map, or (OC/, PR/briefs/) named in session_figures.txt")
mapd = dict(tuple(l.split('\t')) for l in read(os.path.join(A, 'last_map_draft.tsv')).split('\n') if l)
sf = read(os.path.join(IN4, 'session_figures.txt'))
for tok in sorted(set(re.findall(r'`((?:EV|OC|PR|RA|RG)/[^`]*)`', text))):
    head, rest = tok.split('/', 1)
    full = ABBR[head] + '/' + rest
    if head == 'OC' or tok.startswith('PR/briefs/'):
        base = rest.split('/')[-1]
        ok = base == '' or base in sf
        kind = 'session_figures'
        hold = [cut(l, 150) for l in sf.split('\n') if base and base in l][:1]
    elif full.endswith('/'):
        ok = any(d.startswith(full) for d in mapd)
        kind = 'map folder'
        hold = []
    else:
        ok = full in mapd
        kind = 'map'
        hold = [mapd[full]] if ok else []
    if not ok:
        NOTMET.append(f'cited path not found ({kind}): {tok}')
    say(f'  {"ok  " if ok else "MISS"} [{kind}] {tok}' + (f'  <- {hold[0]}' if hold else ''))

say("5. the session's figures used in sections 3-5: lines of IN4/session_figures.txt (at most four per key)")
for key in ('fourteen_outputs', 'baseline_out', '7,682', '7,001', '1,514', 'check_after_phase3', '7,681',
            'TheoremStatements', 'production_run_writes', '.lake', 'lakefile', 'manifest', 'KernelAudit',
            'collectaxioms', 'did not', 'not run', 'specif', 'propos', 'decid', 'my_failures'):
    hits = [l for l in sf.split('\n') if key.lower() in l.lower()]
    say(f'  {key!r}: {len(hits)} line(s)')
    for l in hits[:4]:
        say('      ' + cut(l))

say('6. sections D and E of IN4/session_figures.txt in full (headers found by a line starting with the letter)')
sl = sf.split('\n')
heads = [(i, m.group(1)) for i, l in enumerate(sl) for m in [re.match(r'^(?:#+\s*)?([A-F])\b[.):\s]', l)] if m]
say(f'  headers: {[(i + 1, h) for i, h in heads]}')
for k, (i, h) in enumerate(heads):
    if h in ('D', 'E'):
        j = heads[k + 1][0] if k + 1 < len(heads) else len(sl)
        for l in sl[i:min(j, i + 40)]:
            say('    ' + cut(l))

say('7. my outputs behind sections 4 and 5')
for d in (f'{EV}/process/subagent/state/state_shasum_step6.txt', f'{EV}/process/subagent/state/state_shasum_r2_step4.txt'):
    s = mapd.get(d)
    body = read(os.path.join(SP, s)) if s else None
    if body is None:
        NOTMET.append(f'no source for {d}')
        say(f'  MISS {d}')
        continue
    bl = [l for l in body.split('\n') if l]
    ok = sum(1 for l in bl if l.endswith(': OK'))
    say(f'  {d} <- {s}: {ok} lines ending ": OK", {len(bl)} non-empty lines; last: {cut(bl[-1], 120)}')
aro = read(os.path.join(A, 'after_run_checks_output_2.txt'))
for l in [l for l in aro.split('\n') if re.search(r'7,?681|7,?682|TheoremStatements|rewr|content', l)][:12]:
    say('      after_run_checks_output_2.txt: ' + cut(l, 170))
for fname, keys in (('spec_check.txt', ('R-1', 'R-10', 'F-7')), ('spec_check_addendum.txt', ('R-1', 'R-10')),
                    ('spec_check_v2.txt', ('G-2',)), ('spec_check_v2_facts.txt', ('3.13.12',))):
    body = read(os.path.join(A, fname)) or ''
    for k in keys:
        say(f'  {fname}: {k} occurs {len(re.findall(re.escape(k) + r"(?![0-9])", body))}x')

say("8. the parent's run on the first faulty producer: lines that propose, suggest or offer it")
cands = sorted(glob.glob(os.path.join(A, '*handback*'))) + [os.path.join(A, 'departures.txt')] + \
    [os.path.join(IN2, 'brief_iif_phase2.md'), os.path.join(IN3, 'brief_iif_phase3.md'), os.path.join(IN4, 'session_figures.txt')]
for p in cands:
    for l in (read(p) or '').split('\n'):
        if re.search(r'propos|suggest|offer|recommend', l, re.I) and re.search(r'parent', l, re.I):
            say(f'  {os.path.basename(p)}: {cut(l.strip(), 180)}')

say("9. runs made by the session, from its briefs")
for p in (os.path.join(IN2, 'brief_iif_phase2.md'), os.path.join(IN3, 'brief_iif_phase3.md'), os.path.join(IN4, 'brief_iif_phase4.md')):
    for l in read(p).split('\n'):
        if re.search(r'\d+ runs', l):
            say(f'  {os.path.basename(p)}: {cut(l.strip(), 180)}')

say(f'NOT MET ({len(NOTMET)}):')
for n in NOTMET:
    say('  ' + n)
OUT.close()
