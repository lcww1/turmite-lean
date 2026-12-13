"""Audit of my own four logs for file names that are not absolute (maker: the subagent, Phase 5). Text processing
only; it starts no process. Rule 1 asks for absolute paths also in the log text a command appends. For each of
clock.txt, steps_log.txt, conduct.txt and failures.txt under A, from its first line that names Phase 4 to its end, it
lists every line holding a bare file name (a name with one of the extensions below, not preceded by a slash) or a
relative path with a known folder prefix, with the log's line number, the phase in force and the line (cut at 230
characters). Lines of earlier phases are only counted.
Usage: python3 -I p5_log_text_audit.py OUTFILE
"""
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
EXT = re.compile(r'(?<![/\w.~-])([A-Za-z0-9_][\w.-]*\.(?:txt|md|py|lean|sh|tsv|json|sha256|olean))(?!\w)')
REL = re.compile(r'(?<![/\w.~-])((?:final|stage_1|stage_2|stage_gen|stage_gen_attempt1|docs|TurmiteLean|scripts|EV|'
                 r'place|subagent)/[\w./-]*)')
PH = re.compile(r'(?:PHASE|Phase) (\d[a-z]?)\b')
out_path = sys.argv[1]
out = []
for log in LOGS:
    with open(f'{A}/{log}', encoding='utf-8') as h:
        lines = h.read().split('\n')
    phase, started, earlier, hits = None, False, 0, []
    for i, line in enumerate(lines, 1):
        m = PH.search(line)
        if m and (line.startswith('PHASE') or line.startswith('===') or line.startswith('[')):
            phase = m.group(1)
            if phase.startswith('4') or phase.startswith('5'):
                started = True
        names = EXT.findall(line) + REL.findall(line)
        if not names:
            continue
        if not started:
            earlier += 1
            continue
        hits.append(f'  {log}:{i} [phase {phase}] {sorted(set(names))} | {line[:230]}')
    out.append(f'{log}: {len(lines)} lines; lines with a bare name or relative path before Phase 4: {earlier}; '
               f'from Phase 4 on: {len(hits)}')
    out.extend(hits)
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
