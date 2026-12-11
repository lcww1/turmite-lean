"""Text processing only (Phase 6, Task B, item 4): check the sentences of the session's figures addendum 2 that are
about the subagent's record or work, against the subagent's own files.

  python3 -I p6_addendum2_checks.py OUT

(a) item H'''': each placed log of A/stage_1 and A/stage_2 is, whole, a byte prefix of its source log as it is now,
    and its last line begins "== placed copy ends here";
(b) item H'''': the placed clock copy of A/stage_2 (7,313 bytes) and the session's source size 7,536: what the source
    holds between those offsets and from 7,536 on;
(c) item K'': every `date -u` reading in the four logs against the six working windows the item gives (and Phase 6,
    open, from the session's elaboration of 2026-12-11 01:52:29);
(d) item M: code fences, citations, distinct citations, files cited and citations into the two new modules, in
    A/final/main_text_v2.md;
(e) item K'': the modification times of the seven frozen files and of the verbatim record (metadata only);
(f) item H''': the modification times of the five files the item says were written in Phase 5, the draft it names,
    and the steps-log entry of 2026-12-11 01:30:05;
(g) the steps-log lines that say a file was read whole, in parts.
Writes OUT (exclusive creation) and prints it. Starts no process; reads files under A and file metadata only.
"""
import datetime
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVLOGS = 'place/docs/m2_north_edge_history_shortest_gap_evidence/subagent/logs'
LOGS = ['clock.txt', 'conduct.txt', 'failures.txt', 'steps_log.txt']
UTC = datetime.timezone.utc


def ts(text):
    return datetime.datetime.strptime(text, '%Y-%m-%d %H:%M:%S').replace(tzinfo=UTC)


WINDOWS = [('1', '2026-12-10 22:32:50', '2026-12-10 23:01:24'), ('1b', '2026-12-10 23:10:36', '2026-12-10 23:14:53'),
           ('2', '2026-12-10 23:21:06', '2026-12-10 23:36:03'), ('3', '2026-12-10 23:42:08', '2026-12-10 23:53:00'),
           ('4', '2026-12-11 00:07:14', '2026-12-11 00:55:52'), ('5', '2026-12-11 01:26:20', '2026-12-11 01:46:51'),
           ('6 (open)', '2026-12-11 01:52:29', '2026-12-11 23:59:59')]
FRAMES = [(name, ts(a), ts(b)) for name, a, b in WINDOWS]
DATE_RE = re.compile(r'(?:Mon|Tue|Wed|Thu|Fri|Sat|Sun) Dec +(\d{1,2}) (\d\d:\d\d:\d\d) UTC 2026')


def mtime(path):
    return datetime.datetime.fromtimestamp(os.stat(path).st_mtime, UTC).strftime('%Y-%m-%d %H:%M:%S')


def main(out_path):
    out = []
    out.append('(a) placed logs against their sources')
    for stage in ('stage_1', 'stage_2'):
        for name in LOGS:
            placed = open(f'{A}/{stage}/{EVLOGS}/{name}', 'rb').read()
            source = open(f'{A}/{name}', 'rb').read()
            last = placed.rstrip(b'\n').split(b'\n')[-1]
            out.append(f'  {stage}/{name}: {len(placed)} bytes; byte prefix of the source ({len(source)} bytes now): '
                       f'{source.startswith(placed)}; last line begins "== placed copy ends here": '
                       f'{last.startswith(b"== placed copy ends here")}')
    clock = open(f'{A}/clock.txt', 'rb').read()
    out.append('(b) the clock: bytes 7313 to 7536 of the source, then the line from byte 7536')
    out.append('  ' + repr(clock[7313:7536].decode('utf-8')))
    out.append('  byte 7535 is a newline: ' + str(clock[7535:7536] == b'\n') + '; the line from 7536: '
               + repr(clock[7536:].split(b'\n')[0].decode('utf-8')))
    out.append('(c) date -u readings in the four logs against the working windows of item K\'\'')
    total, outside = 0, []
    for name in LOGS:
        for n, line in enumerate(open(f'{A}/{name}', encoding='utf-8').read().splitlines(), 1):
            for m in DATE_RE.finditer(line):
                total += 1
                when = ts(f'2026-12-{int(m.group(1)):02d} {m.group(2)}')
                inside = [w for w, a, b in FRAMES if a <= when <= b]
                if not inside:
                    outside.append(f'  {name}:{n}: {when:%Y-%m-%d %H:%M:%S} | {line[:150]}')
    out.append(f'  readings: {total}; outside every window: {len(outside)}')
    out.extend(outside)
    v2 = open(f'{A}/final/main_text_v2.md', encoding='utf-8').read()
    fences = sum(1 for line in v2.splitlines() if line.startswith('```'))
    cites = re.findall(r'\(`([^`()]+\.lean):(\d+)`\)', v2)
    files = {path for path, _ in cites}
    new = [c for c in cites if '/PlateauNorthEdgeHistory/' in c[0]]
    out.append(f'(d) main_text_v2.md: fence lines {fences} (code blocks {fences // 2}); citations {len(cites)}, '
               f'distinct {len(set(cites))}, files {len(files)}, into the two new modules {len(new)}')
    out.append('(e) modification times (UTC), metadata only')
    for rel in ['TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean',
                'TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean',
                'scripts/plateau_north_edge_history/KernelAudit.lean',
                'scripts/plateau_north_edge_history/TheoremStatements.lean',
                'scripts/plateau_north_edge_history/check_outputs.py',
                'scripts/plateau_north_edge_history/expected_theorem_statements.txt',
                'scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh',
                'docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md']:
        out.append(f'  {REPO}/{rel}: {mtime(REPO + "/" + rel)}')
    out.append('(f) the Phase 5 files of item H\'\'\' (modification times, UTC) and the steps-log entry of 01:30:05')
    for rel in ['make_stage_2.py', 'p5_names_check.py', 'text_src/make_template_v2.py', 'text_src/make_template_v2b.py',
                'text_src/make_template_v2c.py', 'final/drafts/main_text_v2_draft_02.md']:
        out.append(f'  {A}/{rel}: {mtime(A + "/" + rel)}')
    steps = open(f'{A}/steps_log.txt', encoding='utf-8').read().splitlines()
    for n, line in enumerate(steps, 1):
        if '01:30:05' in line:
            out.append(f'  steps_log.txt:{n}: {line[:120]}')
            out.append(f'  steps_log.txt:{n + 1}: {steps[n][:700]}')
    out.append('(g) steps-log lines that say a file was read whole, in parts')
    for n, line in enumerate(steps, 1):
        for m in re.finditer(r'.{0,160}in parts.{0,60}', line):
            out.append(f'  steps_log.txt:{n}: ...{m.group(0)}...')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p6_addendum2_checks.py OUT')
    main(sys.argv[1])
