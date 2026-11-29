"""main_text_v3_check.py -- Phase 5 step 1: the checks of the third version A/main_text_v3.md before it is frozen.
Read only. (1) Every fragment quoted from the session's failure list in section 6 occurs verbatim (whitespace
normalised) in IN5/my_failures.txt, under the item number the text gives. (2) Every time named in section 6 occurs in
my logs. (3) Every backticked evidence path (EV/, OC/, PR/, RA/, RG/) is a destination of A/last_map.tsv or a path of
IN5/session_tree_list.txt. (4) The figures added for S-2, S-3 and S-4 against the outputs that hold them. Writes
A/main_text_v3_check_output.txt (mode 'x'). ASCII. Usage: python3 -I main_text_v3_check.py"""
import glob, os, re

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN4 = os.path.join(SP, 'iif_inputs_phase4')
IN5 = os.path.join(SP, 'iif_inputs_phase5')
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
ABBR = {'EV': EV, 'OC': EV + '/orchestrator_checks', 'PR': EV + '/process', 'RA': EV + '/regression/audit',
        'RG': EV + '/regression/guard'}
OUT = open(os.path.join(A, 'main_text_v3_check_output.txt'), 'x', encoding='utf-8')
RES = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def check(ok, what):
    RES.append(ok)
    say(('ok   ' if ok else 'FAIL ') + what)


def read(path):
    return open(path, encoding='utf-8').read()


def norm(s):
    return ' '.join(s.split())


text = read(os.path.join(A, 'main_text_v3.md'))
sec6 = text[text.index('## 6 Provenance'):]
say('main_text_v3_check.py -- A/main_text_v3.md')

say('(1) the quoted fragments of the session\'s failure list, in IN5/my_failures.txt')
mf = norm(read(os.path.join(IN5, 'my_failures.txt')))
sub = sec6[sec6.index("**The session's failures**"):sec6.index('**What is not claimed.**')]
items = 0
for line in sub.split('\n'):
    m = re.match(r'- (\d+): ', line)
    if not m:
        continue
    items += 1
    for q in re.findall(r'"([^"]+)"', line):
        i = mf.find(norm(q))
        marks = list(re.finditer(r'(?:^| )(\d{1,2})\. ', mf[:i])) if i >= 0 else []
        item = marks[-1].group(1) if marks else '?'
        check(i >= 0 and item == m.group(1), f'item {m.group(1)}: "{q}" found {mf.count(norm(q))}x, under item {item}')
check(items == 11, f'the list quotes items 0 to 10 ({items} item lines)')
check('`PR/briefs/my_failures_to_phase5.txt`' in sub, 'the list is cited as PR/briefs/my_failures_to_phase5.txt')

say('(2) every time named in section 6, in my logs')
logs = sorted(glob.glob(os.path.join(A, '*.txt')))
logs = [p for p in logs if re.match(r'(failures|conduct|clock|steps_log)(_r\d)?\.txt$', os.path.basename(p))]
logtext = {os.path.basename(p): read(p) for p in logs}
for t in sorted(set(re.findall(r'\d\d:\d\d:\d\d', sec6))):
    where = [n for n, body in logtext.items() if t in body]
    check(bool(where), f'{t} in {where}')

say('(3) every backticked evidence path: a destination of A/last_map.tsv or a path of IN5/session_tree_list.txt')
mine = [l.split('\t')[0] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l]
theirs = [l.split('  <-  ')[0] for l in read(os.path.join(IN5, 'session_tree_list.txt')).split('\n')
          if l and not l.startswith('#')]
alld = mine + theirs
for tok in sorted(set(re.findall(r'`((?:EV|OC|PR|RA|RG)/[^`]*)`', text))):
    head, rest = tok.split('/', 1)
    full = ABBR[head] + '/' + rest
    if full.endswith('/'):
        ok_m = any(d.startswith(full) for d in mine)
        ok_t = any(d.startswith(full) for d in theirs)
    else:
        ok_m, ok_t = full in mine, full in theirs
    check(ok_m or ok_t or tok == 'EV/orchestrator_checks/',
          f'{tok}: {"mine" if ok_m else ""}{" " if ok_m and ok_t else ""}{"the session\'s" if ok_t else ""}'
          f'{" (the abbreviation OC itself)" if tok == "EV/orchestrator_checks/" else ""}')

say('(4) the figures added for S-2, S-3 and S-4')
ts = read(os.path.join(A, 'tree_state_r5.txt'))
check('77\t38\tscripts/verify_parity.sh' in ts and '77 lines added, 38 removed' in text,
      '77 added, 38 removed: tree_state_r5.txt numstat')
check('verify_parity.sh 618' in ts and '618 in all' in text, '618 lines: tree_state_r5.txt')
check('KernelReference.lean 368' in ts and 'new\nfile of 368 lines' in text, '368 lines: tree_state_r5.txt')
check('M\tscripts/verify_parity.sh' in ts and ts.count('\nM\t') + ts.count('\nD\t') + ts.count('\nR') == 1,
      'only scripts/verify_parity.sh differs, nothing deleted or renamed: tree_state_r5.txt name-status')
st = [l for l in read(os.path.join(A, 'status_r5_step0.txt')).split('\n') if l]
unt = [l for l in st if l.startswith('?? ')]
mil = {'?? docs/m2_independent_inventory_case_mode_fallback_evidence/',
       '?? docs/m2_independent_inventory_case_mode_fallback_instruction_verbatim.md',
       '?? scripts/plateau_terminal_sliding/KernelReference.lean'}
check(len(unt) == 20 and mil <= set(unt) and len(set(unt) - mil) == 17,
      f'untracked: {len(unt)} entries, the record, the driver, EV and {len(set(unt) - mil)} others: status_r5_step0.txt')
ar = read(os.path.join(A, 'after_run_checks_output_2.txt'))
check('1182 lines' in ar and '1181 lines' in ar and '(1,181 lines; this one has 1,182)' in text,
      '1,181 and 1,182 lines: after_run_checks_output_2.txt')
check("['Proof-source scan passed for 6 plateau terminal-sliding Lean files.']" in ar, 'the changed line reads 6 before')
sf = read(os.path.join(IN4, 'session_figures.txt'))
check('e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c' in sf and 'e08e7b78...d48c' in text,
      'the digest e08e7b78...d48c: IN4/session_figures.txt (OC/untracked_list_digest.txt)')
check('the same digest as before the previous milestone' in sf, 'the same digest as before the previous milestone')
say(f'RESULT: {sum(RES)} checks met, {len(RES) - sum(RES)} not met')
OUT.close()
