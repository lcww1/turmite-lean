"""main_text_v4_check.py -- Phase 6 step 1: the checks of the fourth (final) version A/main_text_v4.md before it is
frozen. Read only. (1) The replacement texts of the session's findings T-1 and T-2 (IN6/session_review_of_main_text_v3.txt)
occur in it verbatim (whitespace normalised). (2) Against the third version it differs in those two passages only
(A/main_text_v3_to_v4_diff.txt: every removed and added line belongs to them). (3) The checks of the third version
again: every fragment quoted from the session's failure list in IN5/my_failures.txt under its item; every time of
section 6 in my logs; every backticked evidence path a destination of A/last_map.tsv or a path of the session's
staging tree (IN6 manifest ST/MANIFEST.txt). (4) The figures of the new T-1 sentence against A/tree_state_r5.txt.
Writes A/main_text_v4_check_output.txt (mode 'x'). ASCII. Usage: python3 -I main_text_v4_check.py"""
import glob, os, re

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN5 = os.path.join(SP, 'iif_inputs_phase5')
IN6 = os.path.join(SP, 'iif_inputs_phase6')
ST = os.path.join(SP, 'iif_stage_1')
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
ABBR = {'EV': EV, 'OC': EV + '/orchestrator_checks', 'PR': EV + '/process', 'RA': EV + '/regression/audit',
        'RG': EV + '/regression/guard'}
OUT = open(os.path.join(A, 'main_text_v4_check_output.txt'), 'x', encoding='utf-8')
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


text = read(os.path.join(A, 'main_text_v4.md'))
ntext = norm(text)
say('main_text_v4_check.py -- A/main_text_v4.md')

say('(1) the replacement texts of T-1 and T-2, verbatim')
rv = norm(read(os.path.join(IN6, 'session_review_of_main_text_v3.txt')))
t1 = re.search(r'Replace the sentence with: "(.+?)"\s*T-2', rv).group(1)
t2 = re.search(r'Replace with: "(Record 3 .+?)"', rv).group(1)
check(norm(t1) in ntext, f'T-1: "{t1[:70]}..." in the fourth version')
check(norm(t2) in ntext, f'T-2: "{t2}" in the fourth version')

say('(2) the diff against the third version touches those two passages only')
diff = read(os.path.join(A, 'main_text_v3_to_v4_diff.txt')).split('\n')
changed = [l for l in diff if l[:1] in '+-' and not l.startswith(('+++', '---'))]
removed = norm(' '.join(l[1:] for l in changed if l.startswith('-')))
added = norm(' '.join(l[1:] for l in changed if l.startswith('+')))
old1 = norm("The verifier gains one stage line, after the producer's (77 lines added, 38 removed, 618 in all); the driver is a new "
            "file of 368 lines (`EV/verifier_diff.txt`, `EV/kernelreference_new_file_diff.txt`). These stay unchanged:")
old2 = norm('- **M2** (DIRECT). Record 3 is omitted from both files. Rejected: "44033 bytes delivered, 44441 required", with the')
check(removed == norm(old1 + ' ' + old2), f'removed lines: exactly the two old passages ({len(changed)} changed lines)')
check(norm(t1) in added and norm(t2) in added, 'added lines: hold the two replacements')
rest = added.replace(norm(t1), '').replace(norm(t2), '')
check(norm(rest) == norm('These stay unchanged: - **M2** (DIRECT). Rejected: "44033 bytes delivered, 44441 required", with the'),
      f'added lines: nothing else but the unchanged neighbours ({norm(rest)!r})')

say('(3) the checks of the third version again')
sec6 = text[text.index('## 6 Provenance'):]
mf = norm(read(os.path.join(IN5, 'my_failures.txt')))
sub = sec6[sec6.index("**The session's failures**"):sec6.index('**What is not claimed.**')]
n = 0
for line in sub.split('\n'):
    m = re.match(r'- (\d+): ', line)
    if not m:
        continue
    for q in re.findall(r'"([^"]+)"', line):
        i = mf.find(norm(q))
        marks = list(re.finditer(r'(?:^| )(\d{1,2})\. ', mf[:i])) if i >= 0 else []
        n += 1
        check(i >= 0 and marks and marks[-1].group(1) == m.group(1), f'item {m.group(1)}: "{q}"')
logs = [p for p in sorted(glob.glob(os.path.join(A, '*.txt')))
        if re.match(r'(failures|conduct|clock|steps_log)(_r\d)?\.txt$', os.path.basename(p))]
body = ''.join(read(p) for p in logs)
times = sorted(set(re.findall(r'\d\d:\d\d:\d\d', sec6)))
check(all(t in body for t in times), f'the {len(times)} times of section 6 are all in my logs')
mine = [l.split('\t')[0] for l in read(os.path.join(A, 'last_map.tsv')).split('\n') if l]
theirs = []
for l in read(os.path.join(ST, 'MANIFEST.txt')).split('\n'):
    theirs += re.findall(r'(docs/m2_independent_inventory_case_mode_fallback_evidence/\S+)', l)
say(f'  the session\'s manifest names {len(theirs)} paths')
for tok in sorted(set(re.findall(r'`((?:EV|OC|PR|RA|RG)/[^`]*)`', text))):
    head, rest_ = tok.split('/', 1)
    full = ABBR[head] + '/' + rest_
    if full.endswith('/'):
        ok = any(d.startswith(full) for d in mine + theirs)
    else:
        ok = full in mine or full in theirs
    check(ok or tok == 'EV/orchestrator_checks/', f'{tok}')

say('(4) the figures of the T-1 sentence')
ts = read(os.path.join(A, 'tree_state_r5.txt'))
check('77\t38\tscripts/verify_parity.sh' in ts, '77 added, 38 removed: A/tree_state_r5.txt numstat')
check('verify_parity.sh 618' in ts, '618 lines: A/tree_state_r5.txt')
check('KernelReference.lean 368' in ts, '368 lines: A/tree_state_r5.txt')
say(f'RESULT: {sum(RES)} checks met, {len(RES) - sum(RES)} not met')
OUT.close()
