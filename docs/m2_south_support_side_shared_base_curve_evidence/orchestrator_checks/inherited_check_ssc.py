#!/usr/bin/env python3
"""Orchestrator (ssc): check the "Inherited, not reproved" paragraph of a new module's docstring. For each group
"`name`, `name` and `name` (`Label`)" of that paragraph, find where each name is declared among the NAMED Lean files
of a list (built without the closed Replay modules) and print: name | label | file:line of each declaration found |
verdict (OK when some declaring file's base name, or its directory and base name, matches the label). A dotted name is
looked up whole and by its last component. Reads only; text processing only.
usage: python3 -I inherited_check_ssc.py <list file> <module .lean> [<module .lean> ...]"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
lst, mods = sys.argv[1], sys.argv[2:]
files = [l.strip() for l in open(lst, encoding='utf-8') if l.strip()]
assert all('Replay' not in f for f in files)
src = {f: open(REPO + f, encoding='utf-8').read().split('\n') for f in files}
KW = r'(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)'
SPECIAL = {'plateau-separation shadow module': 'PlateauSeparation/Shadow'}


def find(name):
    out = []
    last = name.rsplit('.', 1)[-1]
    pats = [re.compile(r'^(?:private |protected |noncomputable )*' + KW + r'\s+' + re.escape(n) + r"(?![\w'.])") for n in {name, last}]
    for f in files:
        for i, line in enumerate(src[f]):
            if any(p.match(line) for p in pats):
                out.append((f, i + 1))
    return out


for m in mods:
    text = open(m, encoding='utf-8').read()
    a = text.index('**Inherited, not reproved.**')
    b = text.index('\n\n', a)
    para = ' '.join(text[a:b].split())
    para = para[len('**Inherited, not reproved.**'):]
    print('===== %s: paragraph of %d characters' % (m.replace(REPO, ''), len(para)))
    total = bad = 0
    for grp in para.split(';'):
        grp = grp.strip().rstrip('.')
        mm = re.search(r'\((?:`([^`]+)`|([^()`]+))\)\s*$', grp)
        if not mm:
            print('   GROUP WITHOUT A LABEL: %r' % grp[:120])
            bad += 1
            continue
        label = mm.group(1) or mm.group(2)
        names = re.findall(r'`([^`]+)`', grp[:mm.start()])
        for name in names:
            total += 1
            hits = find(name)
            want = SPECIAL.get(label, label.replace('.', '/'))
            ok = any(f[:-5].endswith('/' + want) or f[:-5] == want for f, _ in hits)
            if not ok:
                bad += 1
            print('   %-44s | %-40s | %s | %s' % (name, label, '; '.join('%s:%d' % h for h in hits) or 'NOT FOUND AS A DECLARATION',
                                                 'OK' if ok else 'LOOK'))
    print('   names: %d | to look at: %d' % (total, bad))
