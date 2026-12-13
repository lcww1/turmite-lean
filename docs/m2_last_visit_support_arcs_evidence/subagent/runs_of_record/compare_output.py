"""Phase 3 step 3 (maker: the subagent). Text processing only; it starts no process.

Line-by-line comparison of a run output with an earlier run's output. (1) Every differing line, from difflib's
opcodes over the two line lists, with its side, its line number and its kind. (2) The two outputs with every Lake
progress block removed, compared for equality; a block is a line '<mark> [i/n] Built ...' or '<mark> [i/n] Replayed ...'
together with the 'info: ' message lines and their continuation lines (lines that begin with a space) that follow it.
(3) The info and continuation lines inside blocks, compared as multisets.
Usage: python3 -I compare_output.py NEW OLD OUTFILE
"""
import collections
import difflib
import re
import sys

new_path, old_path, out_path = sys.argv[1:4]


def read(p):
    with open(p, encoding='utf-8') as h:
        text = h.read()
    ends_nl = text.endswith('\n')
    lines = text.split('\n')
    if ends_nl:
        lines.pop()
    return lines, ends_nl


BUILT = re.compile(r'^(\S) \[\d+/\d+\] Built \S')
REPLAYED = re.compile(r'^(\S) \[\d+/\d+\] Replayed \S')


def classify(lines):
    kinds = []
    in_block = False
    parent_info = False
    for line in lines:
        b = BUILT.match(line)
        r = REPLAYED.match(line)
        if b and b.group(1) in ('✔', 'ℹ'):
            kinds.append('Lake compile progress line (module built)')
            in_block, parent_info = True, False
        elif r and r.group(1) == 'ℹ':
            kinds.append('Lake replay progress line (stored messages of a built module replayed)')
            in_block, parent_info = True, False
        elif in_block and line.startswith('info: '):
            kinds.append('info message printed by Lake under a progress line')
            parent_info = True
        elif in_block and parent_info and line.startswith(' '):
            kinds.append('continuation line of such an info message')
        else:
            kinds.append('OTHER')
            in_block, parent_info = False, False
    return kinds


new, new_nl = read(new_path)
old, old_nl = read(old_path)
kn = classify(new)
ko = classify(old)
out = [f'new: {new_path}: {len(new)} lines; ends with a newline: {new_nl}; last line: {new[-1]!r}',
       f'old: {old_path}: {len(old)} lines; ends with a newline: {old_nl}; last line: {old[-1]!r}']
sm = difflib.SequenceMatcher(None, old, new, autojunk=False)
count = collections.Counter()
diff_lines = []
for tag, i1, i2, j1, j2 in sm.get_opcodes():
    if tag == 'equal':
        continue
    diff_lines.append(f'@@ {tag} old {i1 + 1}-{i2} new {j1 + 1}-{j2}')
    for i in range(i1, i2):
        count[('only in old', ko[i])] += 1
        diff_lines.append(f'- old {i + 1} [{ko[i]}] {old[i]}')
    for j in range(j1, j2):
        count[('only in new', kn[j])] += 1
        diff_lines.append(f'+ new {j + 1} [{kn[j]}] {new[j]}')
out.append('differing lines by side and kind:')
for (side, kind), c in sorted(count.items()):
    out.append(f'  {side} | {kind} | {c}')
other = [d for d in diff_lines if '[OTHER]' in d]
out.append(f'differing lines of kind OTHER: {len(other)}')
out.extend('  ' + d for d in other)
fn = [x for x, k in zip(new, kn) if k == 'OTHER']
fo = [x for x, k in zip(old, ko) if k == 'OTHER']
out.append(f'outside Lake progress blocks: new {len(fn)} lines, old {len(fo)} lines, identical in order: {fn == fo}')
if fn != fo:
    for idx, (a, b) in enumerate(zip(fo, fn)):
        if a != b:
            out.append(f'  first difference at filtered line {idx + 1}: old {a!r} new {b!r}')
            break
mn = collections.Counter(x for x, k in zip(new, kn) if k.startswith(('info', 'continuation')))
mo = collections.Counter(x for x, k in zip(old, ko) if k.startswith(('info', 'continuation')))
out.append(f'info and continuation lines inside blocks: new {sum(mn.values())}, old {sum(mo.values())}, '
           f'equal as multisets: {mn == mo}')
if mn != mo:
    for x in sorted((mn - mo).keys()):
        out.append(f'  more often in new ({(mn - mo)[x]}): {x}')
    for x in sorted((mo - mn).keys()):
        out.append(f'  more often in old ({(mo - mn)[x]}): {x}')
out.append('all differing lines:')
out.extend(diff_lines)
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out[:out.index('all differing lines:')]))
