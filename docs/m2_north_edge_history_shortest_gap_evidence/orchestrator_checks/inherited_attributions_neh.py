#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): check the '**Inherited, not reproved.**' paragraph of a new module: every group
`name`, `name` and `name` (`Module`) must name declarations that the source file of that module declares
(a declaration keyword followed by the name's last component as a whole word, or, for a structure field, the
component followed by ' :' at the start of a line). Reads named files only (never a Replay module). Text only.
usage: python3 -I inherited_attributions_neh.py <module file>"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
t = open(sys.argv[1], encoding='utf-8').read()
i = t.index('**Inherited, not reproved.**'); j = t.index('\n\n', i)
para = re.sub(r'\s+', ' ', t[i:j])
groups = re.findall(r'((?:`[^`]+`(?:,| and| with its field)? ?)+)\(`([A-Za-z.]+)`(?:, the sibling module)?\)', para)
total = bad = 0
for names, mod in groups:
    path = 'TurmiteLean/' + ('Highways/' if mod.startswith('Plateau') else '') + mod.replace('.', '/') + '.lean'
    assert 'Replay' not in path
    src = open(REPO + path, encoding='utf-8').read()
    for name in re.findall(r'`([^`]+)`', names):
        total += 1
        short = name.split('.')[-1]
        e = re.escape(short)
        ok = re.search(r'(?m)^\s*(?:private\s+|noncomputable\s+|protected\s+)*(?:theorem|def|abbrev|structure|inductive|class|lemma)\s+(?:[A-Za-z_.]+\.)?' + e + r'(?![A-Za-z0-9_\'])', src) \
            or re.search(r'(?m)^\s+' + e + r'\s*:', src) or re.search(r'(?m)^\s*\|\s*' + e + r'\b', src)
        if not ok:
            bad += 1
            print('   NOT FOUND as a declaration: %s in %s' % (name, path))
print('%s: groups %d | names %d | not found %d' % (sys.argv[1].rsplit('/', 1)[-1], len(groups), total, bad))
print('   modules named:', sorted({m for _, m in groups}))
