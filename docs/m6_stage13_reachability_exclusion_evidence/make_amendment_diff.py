"""Phase A2: write A/docstring_amendment_diff.txt, the unified diff of the three modules from their run-1 texts (A/out,
the texts placed before verifier run 1, hashes asserted) to the final texts (the placed modules, hashes asserted), and
check that every removed or added line is a line of one of the eight old or new texts of the final amendment list.
Every path is written out; the loop only walks the literal list below. Usage: python3 -I make_amendment_diff.py
"""
import difflib, hashlib, json
JSON = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx_inputs_open/docstring_amendment.json'
OUT = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/docstring_amendment_diff.txt'
MODS = [
    ('ReturnChronology.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/out/ReturnChronology.lean',
     'e4fd6f65b9f849a8ac2a90f5131c46f6979f42e4204f5036b92d440f1a733eac',
     '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ReturnChronology.lean',
     'c415ccf31526bc820ba100d770317f4bc6b04b3ced245cc8f82c440e9d487f28'),
    ('Stage13ReturnWindow.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/out/Stage13ReturnWindow.lean',
     'c17600c86d41051ec6d7d36b8ac1220b18c461e14704d798cb515aa1f532da61',
     '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ReturnWindow.lean',
     '05de1809c168fd2e42ce860805009631ae99b6bc3f4454e89f4b6cafc9635a37'),
    ('Stage13ReachabilityExclusion.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/out/Stage13ReachabilityExclusion.lean',
     'd8b67637cea05caf40b071f6a054b15709212e2e7a44abdb7ce3f793e5968c0a',
     '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ReachabilityExclusion.lean',
     '164da5356fbfe42fbfc66506fde0979973100d66714e4db021436caf5e76f0ba'),
]
def rng(s, e):
    length = e - s
    begin = s + 1
    if length == 1:
        return '%d' % begin
    if not length:
        begin -= 1
    return '%d,%d' % (begin, length)
def udiff(a, b, fa, fb, n=3):
    out = ['--- ' + fa, '+++ ' + fb]
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    for group in sm.get_grouped_opcodes(n):
        i1, i2, j1, j2 = group[0][1], group[-1][2], group[0][3], group[-1][4]
        out.append('@@ -%s +%s @@' % (rng(i1, i2), rng(j1, j2)))
        for tag, x1, x2, y1, y2 in group:
            if tag == 'equal':
                out += [' ' + l for l in a[x1:x2]]
            else:
                out += ['-' + l for l in a[x1:x2]]
                out += ['+' + l for l in b[y1:y2]]
    return out
OPENED = []
def rb(p):
    OPENED.append(p)
    return open(p, 'rb').read()
amend = json.loads(rb(JSON).decode('utf-8'))
L = ['Unified diff of the three modules of the m6-stage13-reachability-exclusion milestone, run 1 -> final (Phase A2).',
     'Old: the texts placed before verifier run 1 (kept as A/out/*.lean). New: the placed final texts, verified by run 2.',
     'Every removed and added line belongs to the old or the new text of one of the eight replacements of',
     'docstring_amendment.json (asserted by the script that wrote this file); no statement, proof, name or import line differs.',
     '']
removed = added = 0
for key, old_p, old_sha, new_p, new_sha in MODS:
    a, b = rb(old_p), rb(new_p)
    assert hashlib.sha256(a).hexdigest() == old_sha, (key, 'run-1 text hash')
    assert hashlib.sha256(b).hexdigest() == new_sha, (key, 'final text hash')
    olds = set(l for o, n in amend[key] for l in o.split('\n') if l)
    news = set(l for o, n in amend[key] for l in n.split('\n') if l)
    al, bl = a.decode('utf-8').splitlines(), b.decode('utf-8').splitlines()
    assert len(al) == len(bl), (key, 'line counts differ')
    # run 1 of this script (03:10:39 UTC) used difflib.unified_diff, whose default autojunk heuristic treats the blank
    # line (frequent in a long module) as junk and showed the unchanged blank line 36 of Stage13ReturnWindow.lean as
    # removed and re-added; the same unified layout is now formatted from SequenceMatcher(autojunk=False) opcodes.
    d = udiff(al, bl, 'run1/TurmiteLean/Parity/' + key, 'final/TurmiteLean/Parity/' + key)
    for l in d[2:]:
        if l.startswith('-'):
            assert l[1:] in olds, (key, 'removed line not in an old text', l)
            removed += 1
        elif l.startswith('+'):
            assert l[1:] in news, (key, 'added line not in a new text', l)
            added += 1
    L += d + ['']
    print('%s: %d lines both; %d diff lines' % (key, len(al), len(d)))
L.append('lines removed: %d; lines added: %d (the eight replacements keep every line count)' % (removed, added))
open(OUT, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('lines removed: %d; lines added: %d' % (removed, added))
print('files opened:', ', '.join(OPENED))
print('written:', OUT)
print('AMENDMENT DIFF PASS')
