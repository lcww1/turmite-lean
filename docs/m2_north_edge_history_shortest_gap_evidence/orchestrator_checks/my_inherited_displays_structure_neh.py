#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): for each line range of an INHERITED Lean file that the listing of my_inherited_displays_neh.py
names under (b), print which declarations begin in the range and where a declaration's body begins, so that it can
be said from a file, and not from memory, whether a range holds proof text. NO text of the Lean files is printed:
only line numbers, the declaration keyword and the declaration's name.
A line counts as a HEAD if, outside a block comment, it begins (after `private ` or `protected `, if present) with
theorem, lemma, def, abbrev, structure, instance or example; as a BODY START if it ends with `:= by` or `:=`. The
lines of a range after a body start and before the next head are counted as "body lines" (a docstring or a blank
line that follows a body is counted with it: the count is an upper bound of the proof lines). A range that begins
inside a declaration is marked: its lines before the first head or body start belong to a declaration that began
above the range.
usage: python3 -I my_inherited_displays_structure_neh.py <output file of my_inherited_displays_neh.py> <repository root>"""
import re, sys
if len(sys.argv) != 3:
    sys.exit(__doc__)
listing, repo = sys.argv[1], sys.argv[2].rstrip('/') + '/'
HEAD = re.compile(r'\s*(private |protected )?(theorem|lemma|def|abbrev|structure|instance|example)\b\s*(\S*)')
rows = []
for line in open(listing, encoding='utf-8'):
    m = re.match(r'\s+(\d\d:\d\d:\d\d)\s+(TurmiteLean/\S+\.lean)\s+lines (\d+) to (\d+)\s*$', line)
    if m:
        rows.append((m.group(1), m.group(2), int(m.group(3)), int(m.group(4))))
print('ranges read from the listing: %d' % len(rows))
cache = {}
for ts, f, a, b in rows:
    if f not in cache:
        import os
        if not os.path.isfile(repo + f):
            print('%s  %s  lines %d to %d' % (ts, f, a, b))
            print('    NO SUCH FILE under the given root: the command named a path that does not exist and displayed no line of a Lean file (added 2026-12-11; the first version stopped here)')
            continue
        cache[f] = open(repo + f, encoding='utf-8').read().split('\n')
    L = cache[f]
    # is line a inside a block comment? scan from the top of the file
    indoc = False
    state = []
    for n in range(1, b + 1):
        st = L[n - 1].strip()
        opened = False
        if not indoc and st.startswith('/-'):
            indoc = True; opened = True
        isdoc = indoc
        if indoc and '-/' in st:
            indoc = False
        state.append(isdoc)
    heads = []; bodies = []; body_lines = 0; inbody = None
    first_event = None
    for n in range(a, b + 1):
        s = L[n - 1]; st = s.strip()
        if state[n - 1]:
            if inbody: body_lines += 1
            continue
        m = HEAD.match(s)
        if m:
            heads.append('%d %s%s %s' % (n, m.group(1) or '', m.group(2), m.group(3)))
            inbody = None
            if first_event is None: first_event = n
        elif inbody:
            body_lines += 1
        if re.search(r':=\s*by\s*$', st) or st.endswith(':='):
            bodies.append(n); inbody = n
            if first_event is None: first_event = n
    lead = (first_event - a) if first_event is not None else (b - a + 1)
    print('%s  %s  lines %d to %d (%d lines)' % (ts, f, a, b, b - a + 1))
    print('    declarations that begin in the range: %d%s' % (len(heads), (' | ' + ' | '.join(heads)) if heads else ''))
    print('    body starts at lines: %s | lines after a body start and before the next head: %d | lines before the first head or body start (they belong to what began above the range): %d' % (
        ', '.join(str(x) for x in bodies) if bodies else 'none', body_lines, lead))
