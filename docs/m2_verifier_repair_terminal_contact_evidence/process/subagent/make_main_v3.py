"""make_main_v3.py -- Phase 6, step 1: the third and final version of the report text from the frozen second version.

Usage: python3 -I make_main_v3.py V2_MD OUT_MD CHANGES_TXT
Applies exactly the three replacements that the Phase 6 brief gives (they answer the subagent's remark on P1-15 and
the session's failure 14). Each must occur exactly once in the second version; otherwise the script stops and prints
what stands there, writing nothing. Refuses to overwrite an existing OUT_MD or CHANGES_TXT (rule 11). Writes
CHANGES_TXT: the three changes (id, old, new) and the unified diff of the two versions.
"""
import difflib, os, sys

v2_path, out_path, changes_path = sys.argv[1:4]
for p in (out_path, changes_path):
    if os.path.exists(p):
        sys.exit(f'refusing to overwrite {p}')
v2 = open(v2_path, encoding='utf-8').read()

CHANGES = [
    ('D1', 'Summary',
     'The paper audit is inconclusive: no case is excluded.',
     'The paper audit is inconclusive: it derives no exclusion.'),
    ('D2', 'B8',
     'The contact adds no obstruction.',
     'The audit derives no obstruction from the contact.'),
    ('D3', 'B8',
     'it excludes no family.',
     'it derives no exclusion of any family.'),
]

bad = []
for cid, where, old, new in CHANGES:
    n = v2.count(old)
    if n != 1:
        idx = [i for i in range(len(v2)) if v2.startswith(old[:20], i)]
        context = [v2[max(0, i - 60):i + len(old) + 60].replace('\n', ' ') for i in idx[:3]]
        bad.append(f'{cid} ({where}): "{old}" occurs {n} times; near its first words: {context}')
if bad:
    print('STOP: a replacement does not apply exactly once')
    for b in bad:
        print('  ' + b)
    sys.exit(2)

text = v2
for cid, where, old, new in CHANGES:
    text = text.replace(old, new)
open(out_path, 'x', encoding='utf-8').write(text)

lines = [f'changes_main_v2_to_v3 -- the changes from {os.path.basename(v2_path)} to {os.path.basename(out_path)},',
         'made by make_main_v3.py: exactly the three replacements of the Phase 6 brief, each applied once.', '']
for cid, where, old, new in CHANGES:
    lines += [f'{cid}  {where}', f'  old: {old}', f'  new: {new}', '']
lines += ['=== unified diff of the two versions ===']
lines += list(difflib.unified_diff(v2.split('\n'), text.split('\n'), fromfile=os.path.basename(v2_path),
                                   tofile=os.path.basename(out_path), lineterm=''))
open(changes_path, 'x', encoding='utf-8').write('\n'.join(lines) + '\n')
print(f'3 changes applied; {os.path.basename(out_path)}: {len(text.split())} words; {os.path.basename(changes_path)} written')
