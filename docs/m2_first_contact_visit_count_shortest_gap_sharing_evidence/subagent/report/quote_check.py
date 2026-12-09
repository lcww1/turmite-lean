"""Phase 4: check every tagged quotation of a Markdown text against its source lines (text processing only; starts
no process). Written separately from the generator: it shares no code with it.

Usage: python3 -I quote_check.py <text.md>
A tag is «text»[C:n], «text»[C:n-m], «text»[M2:path:n] or «text»[M2:path:n-m]. C lines are lines of the verbatim
record; M2 paths are repository paths. The quoted text, white space collapsed, must occur in the named lines joined
by single spaces (each line stripped, white space collapsed). Exit status 1 if any tag fails or a guillemet is left
without a tag.
"""
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD_REL = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md'


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def source_text(rel, rng):
    full = os.path.join(REPO, rel)
    if not os.path.isfile(full):
        return None, 'no such file'
    with open(full, encoding='utf-8') as f:
        src = f.read().split('\n')
    try:
        if '-' in rng:
            a, b = (int(x) for x in rng.split('-'))
        else:
            a = b = int(rng)
    except ValueError:
        return None, 'line range is not numeric: %r' % rng
    if a < 1 or b < a or b > len(src):
        return None, 'line range outside the file (%d lines)' % len(src)
    return norm(' '.join(x.strip() for x in src[a - 1:b])), ''


path = sys.argv[1]
with open(path, encoding='utf-8') as f:
    text = f.read()
tag_re = re.compile(r'«(.*?)»\[(C|M2):([^\]]+)\]', re.S)
ok = fail = 0
results = []
for m in tag_re.finditer(text):
    quote, kind, spec = norm(m.group(1)), m.group(2), m.group(3)
    if kind == 'C':
        rel, rng = RECORD_REL, spec
    else:
        rel, _, rng = spec.rpartition(':')
    line_no = text.count('\n', 0, m.start()) + 1
    src, err = source_text(rel, rng)
    if src is None:
        fail += 1
        results.append('FAIL line %d [%s:%s] %s' % (line_no, kind, spec, err))
    elif quote in src:
        ok += 1
        results.append('OK   line %d [%s:%s] %s' % (line_no, kind, spec, quote[:70]))
    else:
        fail += 1
        results.append('FAIL line %d [%s:%s] not found: %s' % (line_no, kind, spec, quote[:120]))
stripped = tag_re.sub('', text)
loose = [text.count('\n', 0, m.start()) + 1 for m in re.finditer(r'[«»]', stripped)]
for r in results:
    print(r)
print('tags checked:', ok + fail, '| OK:', ok, '| FAIL:', fail)
print('guillemets outside a tagged quotation:', len(loose), loose[:20])
sys.exit(1 if fail or loose else 0)
