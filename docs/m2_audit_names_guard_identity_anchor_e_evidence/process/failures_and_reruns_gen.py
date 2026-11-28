"""failures_and_reruns_gen.py -- generates failures_and_reruns.txt: every entry of the subagent's failures.txt and
conduct.txt that carries a clock reading ("[Day Mon DD HH:MM:SS UTC YYYY] ..."), in time order, with its source
file; the untimed entries (the header lines and the initial harness display of conduct.txt) are listed first.
Nothing is reworded: each entry is quoted as logged. The output is opened with mode 'x' (a new version gets a new
name). Usage: python3 -I failures_and_reruns_gen.py FAILURES_TXT CONDUCT_TXT OUT_TXT
"""
import re, sys, time

failures, conduct, out = sys.argv[1:4]
stamp = re.compile(r'^\[(\w{3} \w{3} +\d+ \d\d:\d\d:\d\d UTC \d{4})\] (.*)$')
timed, untimed = [], []
for label, path in (('failures.txt', failures), ('conduct.txt', conduct)):
    for line in open(path, encoding='utf-8').read().splitlines():
        if not line.strip():
            continue
        m = stamp.match(line)
        if m:
            t = time.strptime(m.group(1).replace('  ', ' '), '%a %b %d %H:%M:%S UTC %Y')
            timed.append((time.mktime(t), m.group(1), label, m.group(2)))
        else:
            untimed.append((label, line))
timed.sort(key=lambda e: e[0])
with open(out, 'x', encoding='utf-8') as f:
    f.write('failures_and_reruns.txt -- the subagent\'s failures, reruns, breaches and harness displays, quoted from its\n'
            f'logs (failures.txt, conduct.txt) by failures_and_reruns_gen.py; {len(timed)} timed entries, '
            f'{len(untimed)} untimed lines.\n\n')
    f.write('UNTIMED (headers and the initial harness display):\n')
    for label, line in untimed:
        f.write(f'  [{label}] {line}\n')
    f.write('\nTIMED, in time order:\n')
    for _, t, label, text in timed:
        f.write(f'  {t} [{label}] {text}\n')
print(f'{out}: {len(timed)} timed entries, {len(untimed)} untimed lines')
