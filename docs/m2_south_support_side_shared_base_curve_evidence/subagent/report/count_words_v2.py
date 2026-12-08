"""count_words_v2.py — the counting script of the report text (Phase 5). Subagent scratch tool.

Usage: python3 -I count_words_v2.py TEXT OUTPUT

Text processing only; it starts no process and writes OUTPUT (exclusive creation). It counts, by the brief's rule,
the prose words of TEXT: white-space separated tokens of the lines outside code blocks (``` fences), tables (lines
beginning with |) and block quotations (lines beginning with >). It also gives, for transparency, the words of the
block quotations and of the tables, the longest prose line (in characters) and every prose line over 118 characters,
the number of lines and the per-section counts.
"""
import sys


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: count_words_v2.py TEXT OUTPUT')
    lines = open(sys.argv[1], encoding='utf-8').read().split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    in_code = False
    prose = quotes = tables = 0
    longest = (0, 0)
    over = []
    per = {}
    order = []
    sec = 'title'
    for n, ln in enumerate(lines, 1):
        if ln.startswith('```'):
            in_code = not in_code
            continue
        if in_code:
            continue
        w = len(ln.split())
        if ln.startswith('>'):
            quotes += w
            continue
        if ln.startswith('|'):
            tables += w
            continue
        if ln.startswith('## ') or ln.startswith('### '):
            sec = ln.split(' ', 2)[1]
            order.append(sec)
        prose += w
        per[sec] = per.get(sec, 0) + w
        if len(ln) > longest[0]:
            longest = (len(ln), n)
        if len(ln) > 118:
            over.append(n)
    out = ['count of %s' % sys.argv[1],
           'lines: %d' % len(lines),
           'prose words (outside code blocks, tables and block quotations): %d' % prose,
           'words in block quotations: %d' % quotes,
           'words in tables: %d' % tables,
           'longest prose line: %d characters (line %d)' % longest,
           'prose lines over 118 characters: %d %s' % (len(over), over),
           'by section: ' + ' '.join('%s %d' % (k, per.get(k, 0)) for k in ['title'] + order)]
    with open(sys.argv[2], 'x', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')
    print('\n'.join(out))


main()
