#!/usr/bin/env python3
"""make_main_text_v2.py (Phase 4, Task 1, made from make_main_text_v1.py by make_v2_inputs.py; written by the subagent, Claude Opus 5.5; run with python3 -I).

Builds the report draft A/main_text_v1.md from
  - A/main_text_v1_template.md: the prose, written by the subagent, with five placeholders;
  - part 1 of EV/theorem_correspondence.md: the compact table of targets and declarations (nothing retyped:
    the target column shortened by fixed rules, the hypotheses abbreviated by a legend, five columns copied);
  - EV/plateau_terminal_sliding_theorem_statements.txt: three statements, copied verbatim.
Counts the prose words (rule: whitespace-separated tokens on every line after the head paragraph that is not a
heading line, not a table line and not inside a fenced code block). Refuses to overwrite its outputs.
Writes A/main_text_v1.md and A/make_main_text_v1_out.txt; reads nothing else.
"""
import hashlib
import re
import sys
from pathlib import Path

A = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
         'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts')
EV = Path('/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_terminal_sliding_evidence')
TEMPLATE = A / 'main_text_v2_template.md'
CORR = EV / 'theorem_correspondence.md'
STMT = EV / 'plateau_terminal_sliding_theorem_statements.txt'
OUT = A / 'main_text_v2.md'
LOG = A / 'make_main_text_v2_out.txt'

for p in (OUT, LOG):
    if p.exists():
        sys.exit('refusing: %s exists' % p)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


log = ['make_main_text_v2.py: inputs']
for p in (TEMPLATE, CORR, STMT):
    log.append('  %s  %s (%d bytes)' % (sha256(p), p, p.stat().st_size))

# ---------------------------------------------------------------- part 1 of the correspondence table
corr = CORR.read_text(encoding='utf-8').splitlines()
start = next(n for n, l in enumerate(corr) if l.startswith('## 1. '))
end = next(n for n in range(start + 1, len(corr)) if corr[n].startswith('## '))
rows = [(n + 1, l) for n, l in enumerate(corr[start:end], start) if l.startswith('|')]
HEADER = ('| commission target | Lean name | module:line | exact hypotheses | witness | '
          'offset range or timestamp of the conclusion | conclusion in words | relation to the commissioned form | '
          'foundations |')
assert rows[0][1] == HEADER, rows[0][1]
assert re.fullmatch(r'\|(---\|){9}', rows[1][1]), rows[1][1]
body = rows[2:]
first_line, last_line = body[0][0], body[-1][0]
log.append('part 1 of theorem_correspondence.md: heading line %d; table rows %d (lines %d-%d)'
           % (start + 1, len(body), first_line, last_line))


def cells(row):
    inner = row.strip()
    assert inner.startswith('|') and inner.endswith('|'), row[:80]
    inner = inner[1:-1]
    parts, cur, tick = [], '', False
    for ch in inner:
        if ch == '`':
            tick = not tick
        if ch == '|' and not tick:
            parts.append(cur.strip())
            cur = ''
        else:
            cur += ch
    parts.append(cur.strip())
    assert not tick, row[:80]
    for c in parts:
        assert '|' not in c, c[:80]      # a pipe inside a code span would also break the rendered table
    return parts


LETTER = {
    '`i % 2 = 1` [oddness]': 'O',
    '`j % 2 = 1` [oddness]': 'O',
    '`i < j` [order]': 'L',
    '`BlankReturnDataEq i j` [data equality]': 'D',
    '`FirstSinglePass i j τ` [least witness]': 'W',
}
BINDER = re.compile(r'^(`∀ \([^`]*\)`) \[binder\]$')
KEPT = re.compile(r'^(`[^`]+`) \[([^\[\]]+)\]$')
binders_seen = []
kept_seen = []


def compact_hyps(cell, ndecl):
    out_parts = []
    decls = cell.split(' ‖ ')
    assert len(decls) == ndecl, (cell[:80], ndecl)
    for decl in decls:
        items = [s.strip() for s in decl.split(' · ')]
        odd = [it for it in items if LETTER.get(it) == 'O']
        assert len(odd) in (0, 2), decl
        out = []
        for it in items:
            mb = BINDER.match(it)
            if mb:
                if mb.group(1) not in binders_seen:
                    binders_seen.append(mb.group(1))
                continue
            if it in LETTER:
                letter = LETTER[it]
                if letter == 'O' and 'O' in out:
                    continue
                out.append(letter)
                continue
            mk = KEPT.match(it)
            assert mk, it
            if mk.group(1) not in kept_seen:
                kept_seen.append(mk.group(1))
            out.append(mk.group(1))
        out_parts.append(', '.join(out))
    return ' ‖ '.join(out_parts)


QUOTE = re.compile(r"(?<![\w])'(.+?)'(?![\w])")


def short_target(cell):
    if ': ' in cell:
        head, tail = cell.split(': ', 1)
        if not QUOTE.search(tail):
            cell = head

    def cut(m):
        words = m.group(1).split()
        if len(words) > 14:
            return "'" + ' '.join(words[:10]) + " …'"
        return m.group(0)
    return QUOTE.sub(cut, cell)


table = ['| target (short) | declaration | module:line | hypotheses | witness | exact offset range or timestamp | '
         'relation to the commissioned form |',
         '|---|---|---|---|---|---|---|']
for n, row in body:
    c = cells(row)
    assert len(c) == 9, (n, len(c))
    ndecl = len(c[1].split(' ‖ '))
    assert len(c[2].split(' ‖ ')) == ndecl, n
    table.append('| %s | %s | %s | %s | %s | %s | %s |' % (
        short_target(c[0]), c[1], c[2], compact_hyps(c[3], ndecl), c[4], c[5], c[7]))
log.append('compact table: %d rows; binders left out: %s; hypotheses kept verbatim: %s'
           % (len(table) - 2, ', '.join(binders_seen), ', '.join(kept_seen)))

assert binders_seen == ['`∀ (i j τ : Nat)`', '`∀ (k : Nat)`', '`∀ (x : Cell)`', '`∀ (i j : Nat)`'], binders_seen
legend = ('Legend: O = `i % 2 = 1` and `j % 2 = 1`; L = `i < j`; D = `BlankReturnDataEq i j`; '
          'W = `FirstSinglePass i j τ`; other hypotheses verbatim, in order; binders left out; ‖ separates the '
          'declarations of a row. Generated by the subagent\'s script `process/report_versions/make_main_text_v2.py` in '
          'EV from part 1 of '
          '`theorem_correspondence.md` (lines ' + '%d–%d' % (first_line, last_line) + '), nothing retyped: a '
          'formula after the target\'s first colon dropped, quotations of more than 14 words cut to their first 10 '
          'and "…", the columns of the conclusion in words and of the foundations left out.')

# ---------------------------------------------------------------- the three statements
st = STMT.read_text(encoding='utf-8').splitlines()


def statement(name):
    head = 'TurmiteLean.Highways.PlateauTerminalSliding.' + name + ' :'
    idx = [k for k, l in enumerate(st) if l.startswith(head)]
    assert len(idx) == 1, (name, idx)
    a = idx[0]
    b = a + 1
    while b < len(st) and st[b].startswith(' '):
        b += 1
    lines = st[a:b]
    assert not any('```' in l for l in lines)
    log.append('statement %s: lines %d-%d of %s (%d lines)' % (name, a + 1, b, STMT.name, b - a))
    return ('`%s` (lines %d–%d):\n\n```text\n%s\n```' % (name, a + 1, b, '\n'.join(lines)))


# ---------------------------------------------------------------- assemble
tpl = TEMPLATE.read_text(encoding='utf-8')
subs = {
    '<<TABLE>>': '\n'.join(table),
    '<<LEGEND>>': legend,
    '<<STATEMENT:shifted_data_iff>>': statement('shifted_data_iff'),
    '<<STATEMENT:two_step_slide_iff>>': statement('two_step_slide_iff'),
    '<<STATEMENT:terminal_sliding>>': statement('terminal_sliding'),
}
for k, v in subs.items():
    assert tpl.count(k) == 1, (k, tpl.count(k))
    tpl = tpl.replace(k, v)
assert '<<' not in tpl and '>>' not in tpl
text = tpl if tpl.endswith('\n') else tpl + '\n'


# ---------------------------------------------------------------- word count
def counts(t):
    lines = t.split('\n')
    assert lines[0].startswith('# ')
    i = 1
    while lines[i].strip() == '':
        i += 1
    head_first = i
    while i < len(lines) and lines[i].strip() != '':
        i += 1
    head_end = i
    head_words = sum(len(l.split()) for l in lines[head_first:head_end])
    prose = table_lines = code_lines = heading_lines = 0
    in_code = False
    for n, l in enumerate(lines):
        if n < head_end:
            continue
        if l.startswith('```'):
            in_code = not in_code
            code_lines += 1
            continue
        if in_code:
            code_lines += 1
            continue
        if l.startswith('|'):
            table_lines += 1
            continue
        if l.startswith('#'):
            heading_lines += 1
            continue
        prose += len(l.split())
    assert not in_code
    return dict(head_lines='%d-%d' % (head_first + 1, head_end), head_words=head_words, prose_words=prose,
                table_lines=table_lines, code_lines=code_lines, heading_lines=heading_lines,
                all_tokens=len(t.split()))


wc = counts(text)
OUT.write_text(text, encoding='utf-8')
log.append('output: %s' % OUT)
log.append('  lines %d, bytes %d, sha256 %s' % (text.count('\n'), OUT.stat().st_size, sha256(OUT)))
log.append('word count rule: whitespace-separated tokens on every line after the head paragraph that is not a '
           'heading line (#), not a table line (|) and not inside a fenced code block (```)')
log.append('  ' + ', '.join('%s %s' % kv for kv in wc.items()))
log.append('  prose words within 1,800-3,000: %s' % (1800 <= wc['prose_words'] <= 3000))
LOG.write_text('\n'.join(log) + '\n', encoding='utf-8')
print('\n'.join(log))
