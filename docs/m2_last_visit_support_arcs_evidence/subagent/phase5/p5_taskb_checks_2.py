"""Second set of checks for Task B and for my own counts (maker: the subagent, Phase 5). Text processing only; it
starts no process; it reads files under A only.
(1) The lines of my four logs BEFORE Phase 4 that hold a bare file name or a relative path (the same patterns as
p5_log_text_audit.py), each with the clock reading that follows it in clock.txt where there is one.
(2) Lines 40 to 48 of steps_log.txt in full (Phase 2: the documentation correction and the making of the driver).
(3) The controls results file of the first staging map: rows by exit status; the rows that exit 0; row C23.
(4) The replacements file of the driver: its line count and first lines.
Usage: python3 -I p5_taskb_checks_2.py OUTFILE
"""
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
EXT = re.compile(r'(?<![/\w.~-])([A-Za-z0-9_][\w.-]*\.(?:txt|md|py|lean|sh|tsv|json|sha256|olean))(?!\w)')
REL = re.compile(r'(?<![/\w.~-])((?:final|stage_1|stage_2|stage_gen|stage_gen_attempt1|docs|TurmiteLean|scripts|EV|'
                 r'place|subagent|lvs)/[\w./-]*)')
PH = re.compile(r'(?:PHASE|Phase) (\d[a-z]?)\b')
DATE = re.compile(r'^\w{3} Dec 1[23] \d\d:\d\d:\d\d UTC 2026$')


def lines_of(p):
    with open(p, encoding='utf-8', errors='replace') as h:
        t = h.read()
    ls = t.split('\n')
    if t.endswith('\n'):
        ls.pop()
    return ls


out = ['== (1) lines before Phase 4 with a bare file name or a relative path']
for log in ['clock.txt', 'failures.txt', 'conduct.txt', 'steps_log.txt']:
    ls = lines_of(f'{A}/{log}')
    for i, line in enumerate(ls):
        m = PH.search(line)
        if m and (line.startswith('PHASE') or line.startswith('===') or line.startswith('[')) and \
                (m.group(1).startswith('4') or m.group(1).startswith('5')):
            break
        names = sorted(set(EXT.findall(line) + REL.findall(line)))
        if not names:
            continue
        nxt = ''
        if log == 'clock.txt':
            nxt = next((x for x in ls[i + 1:i + 3] if DATE.match(x)), '')
        out.append(f'{log}:{i + 1} {names} {("[" + nxt + "]") if nxt else ""} | {line[:260]}')
out.append('== (2) steps_log.txt lines 40 to 48')
sl = lines_of(f'{A}/steps_log.txt')
for j in range(40, 49):
    out.append(f'steps_log.txt:{j}: {sl[j - 1][:1500]}')
out.append('== (3) the controls results')
smap = [l.split('\t') for l in lines_of(f'{A}/stage_map_1.tsv')]
src = next(s for r, s in smap if r.endswith('/subagent/controls/results.txt'))
rows = [l for l in lines_of(src)[1:] if l.strip()]
by = {}
for r in rows:
    f = [x.strip() for x in r.split('|')]
    by.setdefault(f[1], []).append(f[0])
out.append(f'source {src}: {len(rows)} rows; by exit status: ' +
           '; '.join(f'{k}: {len(v)} ({", ".join(v)})' for k, v in sorted(by.items())))
for r in rows:
    f = [x.strip() for x in r.split('|')]
    if f[0] == 'C23' or f[1] == '0':
        out.append('  ' + r[:400])
out.append('== (4) the replacements file of the driver')
rp = lines_of(f'{A}/driver_replacements.txt')
out.append(f'{A}/driver_replacements.txt: {len(rp)} lines; first lines: ' + ' || '.join(x[:200] for x in rp[:6]))
with open(sys.argv[1], 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print(f'{len(out)} lines written to {sys.argv[1]}')
