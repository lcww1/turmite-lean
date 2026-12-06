"""Quotation check for the report's text (text processing only; python3 -I; starts no process).

Extends quote_check_paper_v1.py to the whole report. Usage: python3 -I quote_check_main_text_v1.py TEXT [OUTPUT].
Checked:
  - every quotation «text»[TAG] or `text`[TAG] on one line (a backtick quotation inside a «» quotation is part of it);
  - every verbatim block: a line `Verbatim from [TAG]:`, a blank line, then a fenced block whose lines must equal the
    source lines exactly.
TAG is M2:<repository path>:<n> or M2:<path>:<n>-<m> (a file of /Users/liamwelsh/Claude/turmite-lean), or C:<n> or
C:<n>-<m>, a line of the verbatim record docs/m2_lower_row_separation_equality_case_instruction_verbatim.md, whose
lines 10 to 62 are the 53 lines of the commission: C:n is checked against line n - 9 of the extracted commission
(lrs_inputs_open/commission_lrs.txt); the record itself is not read. For one line the quotation must occur in that
line; for a span, in the lines joined by single spaces after stripping each. With OUTPUT the report is also written
there (refusing to overwrite).
"""

import hashlib
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
COMMISSION = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_open/commission_lrs.txt'
QUOTE = re.compile(r'«([^«»\n]*)»\[(M2|C):([^\]]+)\]|`([^`\n]+)`\[(M2|C):([^\]]+)\]')
VERBATIM = re.compile(r'^Verbatim from \[(M2|C):([^\]]+)\]:$')
cache = {}


def source_lines(kind, ref):
    if kind == 'M2':
        rel, spec = ref.rsplit(':', 1)
        path, offset = REPO + '/' + rel, 0
    else:
        spec, path, offset = ref, COMMISSION, 9
    if path not in cache:
        cache[path] = open(path, encoding='utf-8').read().split('\n')
    a, b = (int(x) for x in spec.split('-')) if '-' in spec else (int(spec), int(spec))
    return cache[path][a - 1 - offset:b - offset], a == b


def main():
    if len(sys.argv) not in (2, 3):
        print('usage: quote_check_main_text_v1.py TEXT [OUTPUT]', file=sys.stderr)
        return 2
    out = sys.argv[2] if len(sys.argv) == 3 else None
    if out is not None and os.path.exists(out):
        print('refusing to overwrite ' + out, file=sys.stderr)
        return 1
    raw = open(sys.argv[1], 'rb').read()
    text = raw.decode('utf-8')
    rep = ['quotation check of ' + sys.argv[1] + ' (sha256 ' + hashlib.sha256(raw).hexdigest() + ')']
    ok = fail = guillemets = 0
    lines = text.split('\n')
    in_fence = False
    k = 0
    for number, line in enumerate(lines, 1):
        if line.startswith('```'):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        for m in QUOTE.finditer(line):
            k += 1
            if m.group(1) is not None:
                quote, kind, ref, style = m.group(1), m.group(2), m.group(3), '«»'
                guillemets += 1
            else:
                quote, kind, ref, style = m.group(4), m.group(5), m.group(6), '``'
            try:
                src, single = source_lines(kind, ref)
                hay = src[0] if single else ' '.join(s.strip() for s in src)
                found = bool(src) and quote in hay
            except (OSError, ValueError, IndexError) as error:
                found = False
                quote += ' [' + str(error) + ']'
            ok += found
            fail += not found
            short = quote if len(quote) <= 70 else quote[:40] + ' ... ' + quote[-25:]
            rep.append('%3d %s %s [%s:%s] line %d: %s' % (k, 'OK  ' if found else 'FAIL', style, kind, ref, number, short))
    blocks_ok = blocks_fail = 0
    for i, line in enumerate(lines):
        m = VERBATIM.match(line)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and lines[j] == '':
            j += 1
        if j >= len(lines) or not lines[j].startswith('```'):
            blocks_fail += 1
            rep.append('VERBATIM FAIL line %d: no fenced block follows' % (i + 1))
            continue
        e = j + 1
        while e < len(lines) and not lines[e].startswith('```'):
            e += 1
        body = lines[j + 1:e]
        src, _ = source_lines(m.group(1), m.group(2))
        same = body == src
        blocks_ok += same
        blocks_fail += not same
        rep.append('VERBATIM %s [%s:%s] line %d: %d lines' % ('OK  ' if same else 'FAIL', m.group(1), m.group(2), i + 1,
                                                            len(body)))
    stray = text.count('«') + text.count('»') - 2 * guillemets
    rep.append('RESULT: %d tagged quotations, %d found verbatim in their named source, %d not found; %d verbatim blocks, '
               '%d equal to their source lines, %d not; %d quotation marks outside tagged quotations'
               % (ok + fail, ok, fail, blocks_ok + blocks_fail, blocks_ok, blocks_fail, stray))
    report = '\n'.join(rep) + '\n'
    if out is not None:
        with open(out, 'x', encoding='utf-8') as handle:
            handle.write(report)
    print(report, end='')
    return 0 if fail == 0 and blocks_fail == 0 and stray == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
