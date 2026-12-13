"""Citation check (maker: the subagent). Text processing only; it starts no process; it reads only the Lean files
that the text cites, each by its name (the six closed modules are refused).

Every citation `name` (`path/File.lean:N`) outside fenced code blocks: line N of that repository file must hold the
name as a whole word.
Usage: python3 -I cite_check.py TEXT OUTFILE
"""
import re
import sys

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
CLOSED = {'TurmiteLean/Parity/BlankReplayCandidates.lean', 'TurmiteLean/Parity/BlankReplayCorrespondence.lean',
          'TurmiteLean/Parity/BlankReplayCoverage.lean', 'TurmiteLean/Parity/BlankReplayObservation.lean',
          'TurmiteLean/Parity/BlankReplayState.lean', 'TurmiteLean/Parity/ReplayTraversal.lean'}
text_path, out_path = sys.argv[1:3]
with open(text_path, encoding='utf-8') as h:
    raw = h.read().split('\n')
kept, fence = [], False
for line in raw:
    if line.startswith('```'):
        fence = not fence
        kept.append('')
        continue
    kept.append('' if fence else line)
body = '\n'.join(kept)
pattern = re.compile(r"`([A-Za-z_][A-Za-z0-9_'.τ]*)`\s*\(`([A-Za-z0-9_/.]+\.lean):([0-9]+)`\)")
files = {}
results = []
for m in pattern.finditer(body):
    name, path, n = m.group(1), m.group(2), int(m.group(3))
    line_no = body.count('\n', 0, m.start()) + 1
    if path in CLOSED:
        results.append((line_no, name, path, n, False, 'closed module: not read'))
        continue
    if path not in files:
        with open(WT + '/' + path, encoding='utf-8') as h:
            files[path] = h.read().split('\n')
    target = files[path][n - 1] if 0 < n <= len(files[path]) else ''
    ok = re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])", target) is not None
    results.append((line_no, name, path, n, ok, target.strip()))
bad = [r for r in results if not r[4]]
other = re.findall(r'`[A-Za-z0-9_/.]+\.lean:[0-9]+`', body)
out = [f'text: {text_path}',
       f'citations of the form `name` (`path:N`): {len(results)}, distinct (name, path, line): '
       f'{len(set((r[1], r[2], r[3]) for r in results))}, files read: {len(files)}',
       f'failures: {len(bad)}',
       f'code spans of the form `path:N` in all (with or without a cited name): {len(other)}']
for r in bad:
    out.append(f'  FAIL text line {r[0]}: {r[1]} at {r[2]}:{r[3]}: {r[5]!r}')
out.append('all citations (text line, name, path:line, result, cited line):')
for r in results:
    out.append(f'  {r[0]} {r[1]} {r[2]}:{r[3]} {"ok" if r[4] else "FAIL"} | {r[5]}')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out[:4]))
for r in bad:
    print(f'  FAIL text line {r[0]}: {r[1]} at {r[2]}:{r[3]}')
sys.exit(1 if bad else 0)
