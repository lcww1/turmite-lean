"""Builds the report's second version from its template (maker: the subagent). Text processing only; it starts no
process. It is build_text_v1.py with one change (finding 1 of the Phase 5 brief): a quotation of the commission is
written with the line of the VERBATIM RECORD, «...»[C:n+13] for the commission's line n (both ends of a span + 13).
The placeholders keep the commission's line numbers; the extraction reads record line n + 13, as before.

Placeholders:
  {{QC:n|text}} or {{QC:n|start~~end}}, also {{QC:n-m|...}}: a quotation of the commission's line n (to m), which is
      line n + 13 (to m + 13) of the verbatim record; written as «...»[C:n+13] or «...»[C:(n+13)-(m+13)].
  {{QM:path:n|...}} or {{QM:path:n-m|...}}: the same for a repository file; written as «...»[M2:path:n(-m)].
  {{CODEC:n}} or {{CODEC:n-m}}: a fenced code block with the commission's lines n to m, verbatim.
  {{CODEF:path:a-b}}: a fenced code block with lines a to b of a repository file, verbatim.
  {{CODEREC}}: a fenced code block with the theorem statements of the new driver's run of record, verbatim.
  {{TABLE:snapshot}}, {{TABLE:inventory}}: the tables written by p4_prep.py.
Prose paragraphs and list items are reflowed to at most WIDTH characters; headings, tables, block quotations and code
blocks are left as they are; a code span is never broken.
Usage: python3 -I build_text_v2.py TEMPLATE OUTFILE
"""
import re
import sys

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
RECORD = WT + '/docs/m2_last_visit_support_arcs_instruction_verbatim.md'
STATEMENTS = ('/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record/focused_last_visit_support_arcs/'
              'plateau_last_visit_support_arcs_theorem_statements.txt')
WIDTH = 116
OFFSET = 13
template_path, out_path = sys.argv[1:3]
errors = []


def file_lines(path):
    with open(path, encoding='utf-8') as h:
        text = h.read()
    ls = text.split('\n')
    if text.endswith('\n'):
        ls.pop()
    return ls


record = file_lines(RECORD)
cache = {}


def repo_lines(path):
    if path not in cache:
        cache[path] = file_lines(WT + '/' + path)
    return cache[path]


def span(spec):
    if '-' in spec:
        a, b = spec.split('-')
        return int(a), int(b)
    return int(spec), int(spec)


def collapse(s):
    return ' '.join(s.split())


def extract(source, what, label):
    src = collapse(source)
    if '~~' in what:
        start, end = (collapse(x) for x in what.split('~~'))
    else:
        start = end = collapse(what)
    i = src.find(start)
    if i < 0:
        errors.append(f'{label}: start not found: {start!r}')
        return start
    j = src.find(end, max(i, i + len(start) - len(end)))
    if j < 0:
        errors.append(f'{label}: end not found: {end!r}')
        return start
    return src[i:j + len(end)]


def qc(m):
    spec, what = m.group(1), m.group(2)
    a, b = span(spec)
    source = ' '.join(record[n + OFFSET - 1] for n in range(a, b + 1))
    tag = f'{a + OFFSET}' if a == b else f'{a + OFFSET}-{b + OFFSET}'
    return '«' + extract(source, what, f'C:{tag}') + f'»[C:{tag}]'


def qm(m):
    path, spec, what = m.group(1), m.group(2), m.group(3)
    a, b = span(spec)
    ls = repo_lines(path)
    source = ' '.join(ls[n - 1] for n in range(a, b + 1))
    return '«' + extract(source, what, f'M2:{path}:{spec}') + f'»[M2:{path}:{spec}]'


def codec(m):
    a, b = span(m.group(1))
    return '```\n' + '\n'.join(record[n + OFFSET - 1] for n in range(a, b + 1)) + '\n```'


def codef(m):
    path, spec = m.group(1), m.group(2)
    a, b = span(spec)
    ls = repo_lines(path)
    return '```\n' + '\n'.join(ls[n - 1] for n in range(a, b + 1)) + '\n```'


with open(template_path, encoding='utf-8') as h:
    text = h.read()
text = re.sub(r'\{\{QC:([0-9-]+)\|(.*?)\}\}', qc, text)
text = re.sub(r'\{\{QM:([^:|]+):([0-9-]+)\|(.*?)\}\}', qm, text)
text = re.sub(r'\{\{CODEC:([0-9-]+)\}\}', codec, text)
text = re.sub(r'\{\{CODEF:([^:|]+):([0-9-]+)\}\}', codef, text)
text = text.replace('{{CODEREC}}', '```\n' + '\n'.join(file_lines(STATEMENTS)) + '\n```')
for name in ('snapshot', 'inventory'):
    text = text.replace('{{TABLE:' + name + '}}', '\n'.join(file_lines(f'{A}/final/{name}_table.md')))
left = re.findall(r'\{\{[^}]*\}\}', text)
if left:
    errors.append(f'placeholders left: {left}')


def tokens(s):
    out, cur, in_code = [], '', False
    for word in s.split(' '):
        if word == '':
            continue
        if in_code:
            cur += ' ' + word
        else:
            cur = word
        if word.count('`') % 2 == 1:
            in_code = not in_code
        if not in_code:
            out.append(cur)
            cur = ''
    if cur:
        out.append(cur)
    return out


def wrap(s, first, rest):
    lines, cur, prefix = [], '', first
    for t in tokens(s):
        if cur and len(prefix) + len(cur) + 1 + len(t) > WIDTH:
            lines.append(prefix + cur)
            cur, prefix = t, rest
        else:
            cur = t if not cur else cur + ' ' + t
    if cur:
        lines.append(prefix + cur)
    return lines


out, block, in_fence = [], [], False


def flush():
    global block
    if not block:
        return
    if block[0].startswith('- '):
        items = []
        for line in block:
            if line.startswith('- '):
                items.append(line[2:].strip())
            else:
                items[-1] += ' ' + line.strip()
        for it in items:
            out.extend(wrap(it, '- ', '  '))
    else:
        out.extend(wrap(' '.join(x.strip() for x in block), '', ''))
    block = []


for line in text.split('\n'):
    if line.startswith('```'):
        flush()
        out.append(line)
        in_fence = not in_fence
        continue
    if in_fence:
        out.append(line)
        continue
    if line.strip() == '' or line.startswith('#') or line.startswith('|') or line.startswith('>'):
        flush()
        out.append(line)
        continue
    block.append(line)
flush()
result = '\n'.join(out)
if not result.endswith('\n'):
    result += '\n'
if errors:
    print('ERRORS:')
    print('\n'.join(errors))
    sys.exit(1)
with open(out_path, 'x', encoding='utf-8') as h:
    h.write(result)
print(f'written {out_path}: {result.count(chr(10))} lines')
