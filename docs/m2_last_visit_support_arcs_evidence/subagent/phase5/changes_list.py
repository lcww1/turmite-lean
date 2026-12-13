"""The list of the changed passages from v1 to v2 (maker: the subagent). Text processing only; it starts no process.

It compares main_text_v1.md and main_text_v2.md line by line (difflib), and for each changed passage gives the
finding of the Phase 5 brief that it answers, the lines of v1 and the lines of v2. A passage whose only difference,
after v1's commission tags [C:n] are shifted to [C:n+13] and white space is collapsed, is the tags is finding 1; the
other passages are assigned by the words that the finding put there (a passage may answer more than one finding).
Usage: python3 -I changes_list.py V1 V2 OUTFILE
"""
import difflib
import re
import sys

v1_path, v2_path, out_path = sys.argv[1:4]


def lines_of(p):
    with open(p, encoding='utf-8') as h:
        t = h.read()
    ls = t.split('\n')
    if t.endswith('\n'):
        ls.pop()
    return ls


def shift(s):
    def one(m):
        a, _, b = m.group(1).partition('-')
        return f'[C:{int(a) + 13}' + (f'-{int(b) + 13}' if b else '') + ']'
    return re.sub(r'\[C:([0-9]+(?:-[0-9]+)?)\]', one, s)


def norm(s):
    return ' '.join(s.split())


MARKS = [
    ('the first two versions of this text', 'version wording of the preamble (follows from the second version)'),
    ('in which the commission is lines 14 to 106', '1 (preamble: C marks a line of the record)'),
    ("the primed items D1' and H' are of their addendum", 'the addendum note of line 9'),
    ('frozen before the runs of record', '3'),
    ('the same eight, then', '2'),
    ('the same ten as B', '2'),
    ('Lines 43 and 53 to 54 of the record', '1 (prose reference to record lines)'),
    ('(line 43 of the record)', '1 (prose reference to record lines)'),
    ('(lines 53 and 54 of the record)', '1 (prose reference to record lines)'),
    ('line 47 of the record', '1 (prose reference to record lines)'),
    ('lines 58 and 60 of the record', '1 (prose reference to record lines)'),
    ('line 71 of the record', '1 (prose reference to record lines)'),
    ("of the helper's statement (186)", '4'),
    ('Departures from the route, by the source:', '5'),
    ('the cells outside F and so outside M', '7'),
    ('The term that stays free is those parities.', '6'),
    ('No further constraint forcing the count was found.', '6'),
    ('at a shortest-gap tuple (ρ with', '8 (i)'),
    ('with admissibility', '8 (ii)'),
    ('holds no tool call of the subagent between either pair of stamps', '9'),
    ("Item H' continues H", '11'),
    ('orchestrator_transcript_audits.txt', '11'),
    ("are counted in the evidence folder's", '10'),
    ('none of the 708 tool calls up to the fourth hand-back', '12'),
    ('2026-12-13 02:55:19 GMT', '11 (the subagent part)'),
    ('none in Phase 5 up to this text', '11 (the subagent part)'),
    ('in one command of Phase 4, two object specifications', '11 (the subagent part, Phase 4)'),
    ("found by the subagent's audit of its logs in Phase 5",
     'BEYOND THE FINDINGS: one more Phase 1 command (00:27:39 GMT) in the count of non-absolute names in log text, '
     'found by my audit of my logs in Phase 5'),
    ('GMT); during run 1 of Phase 3', '11 (the subagent part: the list of compactions gains a third item)'),
    ("in Phase 5, after it had read the session's three texts", '11 (the subagent part, the compaction of Phase 5)'),
]

a, b = lines_of(v1_path), lines_of(v2_path)
sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
out = [f'changes from {v1_path} to {v2_path}: one passage per line, the finding of the Phase 5 brief, the lines of v1 '
       'and the lines of v2 (a range a-b; "none" where a passage is only inserted or only removed)']
count = 0
for tag, i1, i2, j1, j2 in sm.get_opcodes():
    if tag == 'equal':
        continue
    count += 1
    t1 = '\n'.join(a[i1:i2])
    t2 = '\n'.join(b[j1:j2])
    joined2 = norm(t2)
    if norm(shift(t1)) == joined2:
        labels = ['1 (tags as lines of the record, text otherwise unchanged)']
    else:
        labels = sorted({lab for mark, lab in MARKS if mark in joined2})
        if 'No further constraint forcing the count was found.' in norm(t1) and \
                'No further constraint forcing the count was found.' not in joined2:
            labels.append('6 (the second wording taken out of (a))')
        if '[C:' in t1 and not any(x.startswith('1 ') for x in labels):
            labels.append('1 (tags in the same passage)')
        if not labels:
            labels = ['UNASSIGNED']
    r1 = f'{i1 + 1}-{i2}' if i2 > i1 else 'none'
    r2 = f'{j1 + 1}-{j2}' if j2 > j1 else 'none'
    out.append(f'finding {"; ".join(labels)} | v1 lines {r1} | v2 lines {r2}')
out.append(f'passages: {count}; unassigned: {sum(1 for x in out if "UNASSIGNED" in x)}')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
