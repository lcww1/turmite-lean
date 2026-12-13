"""Quotation check (maker: the subagent). Text processing only; it starts no process.

Every «text»[C:n], «text»[C:n-m], «text»[M2:path:n] and «text»[M2:path:n-m] outside fenced code blocks: the text,
white space collapsed, must occur in the named line or lines joined by single spaces (line n of the commission is
line n + 13 of the verbatim record). A guillemet that does not open a tagged quotation is reported.
Usage: python3 -I quote_check.py TEXT OUTFILE
"""
import re
import sys

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
RECORD = 'docs/m2_last_visit_support_arcs_instruction_verbatim.md'
text_path, out_path = sys.argv[1:3]


def read_lines(rel):
    with open(WT + '/' + rel, encoding='utf-8') as h:
        content = h.read()
    ls = content.split('\n')
    if content.endswith('\n'):
        ls.pop()
    return ls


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

pattern = re.compile(r'«([^«»]*)»\[(C|M2):([^\]]+)\]')
results, failures = [], []
for m in pattern.finditer(body):
    quote = ' '.join(m.group(1).split())
    kind, ref = m.group(2), m.group(3)
    line_no = body.count('\n', 0, m.start()) + 1
    if kind == 'C':
        path, spec = RECORD, ref
        offset = 13
    else:
        path, spec = ref.rsplit(':', 1)
        offset = 0
    a, _, b = spec.partition('-')
    a = int(a)
    b = int(b) if b else a
    src_lines = read_lines(path)
    source = ' '.join(' '.join(src_lines[n + offset - 1].split()) for n in range(a, b + 1))
    ok = quote in ' '.join(source.split())
    results.append((line_no, kind, ref, ok, quote))
    if not ok:
        failures.append((line_no, kind, ref, quote))
stray = []
for m in re.finditer('«', body):
    if not pattern.match(body, m.start()):
        stray.append(body.count('\n', 0, m.start()) + 1)
for m in re.finditer('»', body):
    after = body[m.end():m.end() + 4]
    if not (after.startswith('[C:') or after.startswith('[M2:')):
        stray.append(body.count('\n', 0, m.start()) + 1)
out = [f'text: {text_path}',
       f'tagged quotations: {len(results)} (C: {sum(1 for r in results if r[1] == "C")}, '
       f'M2: {sum(1 for r in results if r[1] == "M2")})',
       f'failures: {len(failures)}',
       f'guillemets outside a tagged quotation (text line numbers): {stray if stray else "none"}']
for f in failures:
    out.append(f'  FAIL line {f[0]} [{f[1]}:{f[2]}] {f[3]!r}')
out.append('all tagged quotations (text line, tag, result, text):')
for r in results:
    out.append(f'  {r[0]} [{r[1]}:{r[2]}] {"ok" if r[3] else "FAIL"} {r[4]}')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out[:4]))
for f in failures:
    print(f'  FAIL line {f[0]} [{f[1]}:{f[2]}] {f[3]!r}')
sys.exit(1 if failures or stray else 0)
