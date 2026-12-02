"""make_candidate_v4.py -- builds candidate v4 of the focused driver from the BASE (the placed script of c03ea00f, read
from its OPEN copy) and guard/candidate_v4_parts.txt, exactly as make_candidate_v3.py builds v3 (the same parser and
checks; only the paths differ). Each part replaces one base line range, after the sha256 of the replaced base lines
(joined by newlines, plus a final newline) has been checked. Writes (exclusive create)
guard/verify_plateau_slide_failure_candidate_v4.sh and guard/make_candidate_v4_log.txt under A; then compares v4 with
v3 line by line (difflib) and reports whether every differing line is a comment line. Starts no process.
Usage: python3 -I make_candidate_v4.py"""
import difflib
import hashlib
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
BASE = SP + '/nsc_inputs_open/base_driver/verify_plateau_slide_failure.sh'
BASE_SHA = 'f593776f6af0877053b3d47bfbd3232c676047216df55d0ba6bf9d6d95deb39c'
PARTS = A + '/guard/candidate_v4_parts.txt'
OUT = A + '/guard/verify_plateau_slide_failure_candidate_v4.sh'
LOG = A + '/guard/make_candidate_v4_log.txt'
V3 = A + '/guard/verify_plateau_slide_failure_candidate_v3.sh'
V3_SHA = 'cb6eca9751a61ef07200f19e446bbdb5e784da79fd7a1b2ed30e1634b5304cd0'


def sha(b):
    return hashlib.sha256(b).hexdigest()


base_bytes = open(BASE, 'rb').read()
assert sha(base_bytes) == BASE_SHA, 'the base is not the placed script of c03ea00f'
base_lines = base_bytes.decode('utf-8').split('\n')
assert base_lines[-1] == '', 'the base does not end with a newline'
base_lines = base_lines[:-1]
parts_bytes = open(PARTS, 'rb').read()
parts_lines = parts_bytes.decode('utf-8').split('\n')
assert parts_lines[-1] == ''
parts_lines = parts_lines[:-1]
first = next(i for i, l in enumerate(parts_lines) if l.startswith('@@@@ '))
parts, current = [], None
for line in parts_lines[first:]:
    if line.startswith('@@@@ '):
        words = line.split()
        if words[1] == 'END':
            assert current is not None and len(words) == 2
            parts.append(current)
            current = None
            break
        assert words[1] == 'REPLACE' and len(words) == 4, line
        if current is not None:
            parts.append(current)
        start, end = (int(x) for x in words[2].split('-'))
        current = dict(start=start, end=end, sha=words[3], new=[])
    else:
        current['new'].append(line)
assert current is None, 'the parts file does not end with @@@@ END'
log = [f'make_candidate_v4.py: base {BASE} sha256 {BASE_SHA} ({len(base_lines)} lines, {len(base_bytes)} bytes)',
       f'parts {PARTS} sha256 {sha(parts_bytes)} ({len(parts_lines)} lines); {len(parts)} parts']
previous_end = 0
for p in parts:
    assert previous_end < p['start'] <= p['end'] <= len(base_lines), ('ranges out of order or overlapping', p)
    previous_end = p['end']
    old = '\n'.join(base_lines[p['start'] - 1:p['end']]) + '\n'
    assert sha(old.encode('utf-8')) == p['sha'], ('the base lines differ from the part', p['start'], p['end'])
    widest = max(len(l) for l in p['new'])
    assert p['new'] and widest <= 120, ('a new line is wider than 120 characters', p['start'], widest)
    log.append(f'  base {p["start"]}-{p["end"]} ({p["end"] - p["start"] + 1} lines, sha256 {p["sha"]} checked) -> '
               f'{len(p["new"])} new lines, widest {widest}')
result = list(base_lines)
for p in reversed(parts):
    result[p['start'] - 1:p['end']] = p['new']
out_bytes = ('\n'.join(result) + '\n').encode('utf-8')
with open(OUT, 'xb') as f:
    f.write(out_bytes)
log.append(f'wrote {OUT}: {len(result)} lines, {len(out_bytes)} bytes, sha256 {sha(out_bytes)}')
v3_bytes = open(V3, 'rb').read()
assert sha(v3_bytes) == V3_SHA
v3_lines = v3_bytes.decode('utf-8').split('\n')[:-1]
changed = []
for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=v3_lines, b=result, autojunk=False).get_opcodes():
    if tag != 'equal':
        changed.append((tag, i1 + 1, i2, j1 + 1, j2))
non_comment = [l for tag, i1, i2, j1, j2 in changed for l in v3_lines[i1 - 1:i2] + result[j1 - 1:j2]
               if not l.lstrip().startswith('#')]
log.append(f'v3 -> v4: {len(changed)} changed regions {changed}; non-comment lines among them: {len(non_comment)}')
with open(LOG, 'x', encoding='utf-8') as f:
    f.write('\n'.join(log) + '\n')
print('\n'.join(log))
sys.exit(0 if not non_comment else 1)
