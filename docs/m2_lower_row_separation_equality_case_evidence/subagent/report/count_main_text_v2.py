"""Word counts and line lengths of the report's text, second version (text processing only; python3 -I; no process).

Usage: python3 -I count_main_text_v2.py TEXT [OUTPUT]
Changed from count_main_text_v1.py, which counted as "prose" every line outside fenced code blocks and tables, block
quotations included: the Phase 5 brief defines prose words as the words outside code blocks, tables AND block
quotations, and applies its two limits to them. This version reports three counts per section:
  all    every line of the section (heading, prose, block quotations, tables, fenced code blocks);
  v1     what count_main_text_v1.py called prose (fence lines, lines inside fenced blocks and table rows left out);
  prose  the brief's prose words: also every block quotation line (first non-blank character '>') left out.
Groups: G1 = sections 1-4 and 7-10 (at most 3,400 prose words), G2 = sections 5 and 6 (at most 4,300). Sections are
the lines from one '## <n>. ' heading to the next; the lines before section 1 are section 0. Line lengths are counted
in characters (Unicode code points); the limit of 118 applies outside fenced code blocks, tables (lines starting
with '|') and block quotations. With OUTPUT the result is also written there (refusing to overwrite).
"""

import hashlib
import os
import re
import sys

LIMIT = 118
HEAD = re.compile(r'^## (\d+)\. ')


def main():
    if len(sys.argv) not in (2, 3):
        print('usage: count_main_text_v2.py TEXT [OUTPUT]', file=sys.stderr)
        return 2
    out = sys.argv[2] if len(sys.argv) == 3 else None
    if out is not None and os.path.exists(out):
        print('refusing to overwrite ' + out, file=sys.stderr)
        return 1
    raw = open(sys.argv[1], 'rb').read()
    lines = raw.decode('utf-8').split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    rep = ['counts of ' + sys.argv[1] + ' (sha256 ' + hashlib.sha256(raw).hexdigest() + '; ' + str(len(lines))
           + ' lines)']
    section = 0
    w_all, w_v1, w_prose = {}, {}, {}
    in_fence = False
    longest = (0, 0)
    over, over_exempt = [], []
    for number, line in enumerate(lines, 1):
        m = HEAD.match(line)
        if m and not in_fence:
            section = int(m.group(1))
        fence = line.startswith('```')
        inside = in_fence or fence
        if fence:
            in_fence = not in_fence
        table = line.startswith('|')
        quote = line.lstrip().startswith('>')
        n = len(line.split())
        w_all[section] = w_all.get(section, 0) + n
        if not inside and not table:
            w_v1[section] = w_v1.get(section, 0) + n
            if not quote:
                w_prose[section] = w_prose.get(section, 0) + n
        if inside or table or quote:
            if len(line) > LIMIT:
                over_exempt.append((number, len(line), 'code' if inside else 'table' if table else 'quote'))
        else:
            if len(line) > longest[0]:
                longest = (len(line), number)
            if len(line) > LIMIT:
                over.append((number, len(line)))
    for s in sorted(w_all):
        rep.append('section %2d: %5d all, %5d v1, %5d prose' % (s, w_all[s], w_v1.get(s, 0), w_prose.get(s, 0)))
    for name, group, limit in (('G1 (sections 1-4, 7-10)', [1, 2, 3, 4, 7, 8, 9, 10], 3400),
                               ('G2 (sections 5-6)', [5, 6], 4300)):
        a = sum(w_all.get(s, 0) for s in group)
        v = sum(w_v1.get(s, 0) for s in group)
        p = sum(w_prose.get(s, 0) for s in group)
        rep.append('%s: %d prose words (limit %d: %s); %d by the v1 count; %d counting every line'
                   % (name, p, limit, 'within' if p <= limit else 'OVER', v, a))
    rep.append('in all: %d prose words; %d counting every line of the file' % (sum(w_prose.values()),
                                                                             sum(w_all.values())))
    rep.append('longest line outside fenced code blocks, tables and block quotations: %d characters (line %d)'
               % longest)
    rep.append('lines over %d characters outside them: %d%s' % (LIMIT, len(over),
               '' if not over else ' -> ' + ', '.join('%d (%d)' % o for o in over)))
    rep.append('lines over %d characters inside them (allowed): %d' % (LIMIT, len(over_exempt)))
    text = '\n'.join(rep) + '\n'
    if out is not None:
        with open(out, 'x', encoding='utf-8') as handle:
            handle.write(text)
    print(text, end='')
    g1 = sum(w_prose.get(s, 0) for s in [1, 2, 3, 4, 7, 8, 9, 10])
    g2 = sum(w_prose.get(s, 0) for s in [5, 6])
    return 0 if not over and g1 <= 3400 and g2 <= 4300 else 1


if __name__ == '__main__':
    sys.exit(main())
