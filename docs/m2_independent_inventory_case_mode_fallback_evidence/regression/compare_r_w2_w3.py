"""compare_r_w2_w3.py -- Phase 2: the driver's outputs of record of Phase 1 (A/w2/runs) against those of Phase 2
(A/w3/runs), run by run, matched by label (the run file's name without its sequence number; standard output .out and
standard error .err separately). Each pair is: raw identical; identical after normalising the workdir (w2, w3 -> wN)
and the driver's error position (:307:0: in v1, :310:0: in v2 -> :LINE:0:); identical after that AND D1's rewording
("is not the required one either:" -> "is not the one this environment requires:"); or different -- then every
differing line is shown. Runs present in one phase only are listed. Reads only under A; writes A/compare_r_w2_w3.txt
(mode 'x'). ASCII. Usage: python3 -I compare_r_w2_w3.py"""
import difflib, os, re

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OUT = open(os.path.join(A, 'compare_r_w2_w3.txt'), 'x', encoding='utf-8')
NL = chr(10)


def say(line=''):
    OUT.write(line + NL)
    print(line)


def runs(w):
    d = os.path.join(A, w, 'runs')
    out = {}
    for n in sorted(os.listdir(d)):
        if 'driver' in n and (n.endswith('.out') or n.endswith('.err')):
            label = re.sub('^[0-9][0-9][0-9]_', '', n)
            assert label not in out, (w, label)
            out[label] = open(os.path.join(d, n), 'rb').read().decode('utf-8', 'replace')
    return out


def norm(t):
    t = t.replace('/iif/w2/', '/iif/wN/').replace('/iif/w3/', '/iif/wN/')
    return re.sub('KernelReference[.]lean:(307|310):0:', 'KernelReference.lean:LINE:0:', t)


def d1(t):
    return t.replace('is not the required one either:', 'is not the one this environment requires:')


a, b = runs('w2'), runs('w3')
say(f'compare_r_w2_w3.txt -- the driver outputs of A/w2/runs ({len(a)} files) against A/w3/runs ({len(b)} files)')
raw, normed, d1only, other = [], [], [], []
for label in sorted(set(a) & set(b)):
    x, y = a[label], b[label]
    if x == y:
        raw.append(label)
    elif norm(x) == norm(y):
        normed.append(label)
    elif d1(norm(x)) == norm(y):
        d1only.append(label)
    else:
        other.append(label)
say(f'  in both phases: {len(set(a) & set(b))}; raw identical {len(raw)}; identical up to the workdir and the error '
    f'position {len(normed)}; identical up to those and D1 {len(d1only)}; other differences {len(other)}')
say(f'  only in Phase 1: {sorted(set(a) - set(b))}')
say(f'  only in Phase 2: {sorted(set(b) - set(a))}')
say('')
say('=== identical up to the workdir and the error position only')
for label in normed:
    say('  ' + label)
say('')
say('=== identical up to those and D1 (the lines that D1 changed are shown)')
for label in d1only:
    lines = [l for l in difflib.ndiff(norm(a[label]).split(NL), norm(b[label]).split(NL)) if l[:2] in ('- ', '+ ')]
    say(f'  {label}:')
    for l in lines:
        say('      ' + l[:260])
say('')
say('=== other differences (every differing line)')
for label in other:
    say(f'  {label}:')
    for l in difflib.ndiff(norm(a[label]).split(NL), norm(b[label]).split(NL)):
        if l[:2] in ('- ', '+ '):
            say('      ' + l[:300])
OUT.close()
