"""Quotation check for paper_v1 (text processing only; python3 -I; starts no process).

Usage: python3 -I quote_check_paper_v1.py PAPER [OUTPUT]. Every quotation of the paper is marked «text»[TAG], or, in
the replacement passages written in the parent audit's own style, `text`[TAG] (one source line of the paper; such a
quotation inside a «» quotation is part of that quotation and is not checked separately), with TAG
either M2:<repository path>:<n> or M2:<repository path>:<n>-<m> (a file of /Users/liamwelsh/Claude/turmite-lean) or
K:<n> or K:<n>-<m> (a line of the commission as extracted for the session,
/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_open/commission_lrs.txt; the record in the repository is
not read). For one line the text must occur in that line; for a span, in the lines n to m, each stripped of leading and
trailing white space and joined by single spaces. The script also counts the marks « and » that belong to no tagged
quotation. With OUTPUT it writes its report there (refusing to overwrite); it always prints the report.
"""

import hashlib
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
COMMISSION = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_open/commission_lrs.txt'
QUOTE = re.compile(r'«([^«»]*)»\[(M2|K):([^\]]+)\]|`([^`\n]+)`\[(M2|K):([^\]]+)\]')


def span(lines, spec):
    if '-' in spec:
        a, b = (int(part) for part in spec.split('-'))
        return ' '.join(line.strip() for line in lines[a - 1:b])
    return lines[int(spec) - 1]


def main():
    if len(sys.argv) not in (2, 3):
        print('usage: quote_check_paper_v1.py PAPER [OUTPUT]', file=sys.stderr)
        return 2
    paper = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) == 3 else None
    if out is not None and os.path.exists(out):
        print('refusing to overwrite ' + out, file=sys.stderr)
        return 1
    raw = open(paper, 'rb').read()
    text = raw.decode('utf-8')
    cache = {}
    rep = ['quotation check of ' + paper + ' (sha256 ' + hashlib.sha256(raw).hexdigest() + ')']
    ok = fail = guillemets = 0
    for k, m in enumerate(QUOTE.finditer(text), 1):
        if m.group(1) is not None:
            quote, kind, ref, style = m.group(1), m.group(2), m.group(3), '«»'
            guillemets += 1
        else:
            quote, kind, ref, style = m.group(4), m.group(5), m.group(6), '``'
        raw_quote = quote
        if kind == 'M2':
            rel, spec = ref.rsplit(':', 1)
            source = REPO + '/' + rel
        else:
            source, spec = COMMISSION, ref
        try:
            if source not in cache:
                cache[source] = open(source, encoding='utf-8').read().split('\n')
            found = quote in span(cache[source], spec)
        except (OSError, ValueError, IndexError) as error:
            found = False
            quote = quote + ' [' + str(error) + ']'
        if found:
            ok += 1
        else:
            fail += 1
        short = quote if len(quote) <= 70 else quote[:40] + ' ... ' + quote[-25:]
        rep.append('%3d %s %s [%s:%s] %d chars: %s' % (k, 'OK  ' if found else 'FAIL', style, kind, ref,
                                                     len(raw_quote), short))
    stray = text.count('«') + text.count('»') - 2 * guillemets
    rep.append('RESULT: %d tagged quotations, %d found verbatim in their named source, %d not found; %d quotation marks '
               'outside tagged quotations' % (ok + fail, ok, fail, stray))
    report = '\n'.join(rep) + '\n'
    if out is not None:
        with open(out, 'x', encoding='utf-8') as handle:
            handle.write(report)
    print(report, end='')
    return 0 if fail == 0 and stray == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
