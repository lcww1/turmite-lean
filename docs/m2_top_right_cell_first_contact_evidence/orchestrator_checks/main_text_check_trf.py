#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): mechanical checks of the report's text against the
files it quotes. (1) a code block equals the run of record's captured signature, byte for byte; (2) the inventory:
every one of the declarations of the run of record's table is named in the text, and each table row of the text (a
line that starts with an index 0 to N-1 inside a code block, or a Markdown table row whose first cell is such an
index) is compared with the run of record's table and transcript (index, kind, defining module, name, dependencies);
(3) every 64-digit hexadecimal string of the text against the sha256 of the milestone's files and of the files the
session's figures name; every line of the shape `path | lines | bytes | sha256` against the file; (4) section 5: the
bytes of the session's passages file occur exactly once; (5) words (all, and outside section 5), lines, the longest
line outside code blocks and tables; (6) contexts of the words that the brief restricts (formalis-, independent,
nearer, pushed, tagged), 40-digit hexadecimal strings, paths outside the repository, e-mail shapes, the letter x used
as a cell name outside section 5 and outside code. Reads only; writes nothing.
usage: python3 -I main_text_check_trf.py <text> <passages file> <figures file>"""
import hashlib, os, re, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
REC = SP + 'trf_record/focused_top_right_cell/'
t = open(sys.argv[1], encoding='utf-8').read()
passages = open(sys.argv[2], encoding='utf-8').read()
figures = open(sys.argv[3], encoding='utf-8').read()
sha = lambda b: hashlib.sha256(b).hexdigest()
print('text: %d bytes, %d lines, sha256 %s' % (len(t.encode()), t.count('\n'), sha(t.encode())))

blocks = re.findall(r'```[a-z]*\n(.*?)```', t, flags=re.S)
sig = open(REC + 'plateau_top_right_cell_theorem_statements.txt', encoding='utf-8').read()
print('(1) code blocks: %d | one of them equals the run of record\'s signature file byte for byte: %s' % (len(blocks), sig in blocks))


def ident(field):
    parts = field.split('/')[1:]
    return [bytes.fromhex(p[2:]).decode() if p.startswith('s:') else p[2:] for p in parts]


rows = open(REC + 'plateau_top_right_cell_kernel_declarations.txt', encoding='utf-8').read().split('\n')[1:-2]
trans = open(REC + 'plateau_top_right_cell_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
want = []
for r, tr in zip(rows, trans):
    f = r.split(' ')
    name = ident(f[4]); mod = ident(f[3])
    private = name[0] == '_private'
    short = '.'.join(name[len(name) - 1 - name[::-1].index('PlateauTopRightCell') + 1:])
    deps = tr[tr.index('[') + 1:tr.rindex(']')] if '[' in tr else ''
    want.append((f[1], f[2], mod[-1], short, private, deps))
print('(2) declarations in the run of record\'s table: %d (transcript lines %d)' % (len(want), len(trans)))
named = [w for w in want if w[3] in t]
print('    short names that occur in the text: %d of %d %s' % (len(named), len(want), [w[3] for w in want if w[3] not in t][:6]))
cand = []
for l in t.split('\n'):
    m = re.match(r'^\|?\s*(\d{1,2})\s*\|?\s+(.*)$', l)
    if m and int(m.group(1)) < len(want) and any(w[3] in l for w in want):
        cand.append((int(m.group(1)), l))
okrows = 0
for i, l in cand:
    w = want[i]
    cells = l
    good = w[1] in cells and w[3] in cells and all(d.strip() in cells for d in w[5].split(',') if d.strip()) and (
        ('private' in cells) == w[4] or not w[4])
    okrows += good
    if not good:
        print('    ROW TO LOOK AT: %r against %r' % (l[:150], w))
print('    table rows of the text that begin with an index: %d | consistent with the run of record (kind, name, dependencies): %d | indices covered: %s' % (
    len(cand), okrows, sorted(set(i for i, _ in cand)) == list(range(len(want)))))

known = {}
for dp, dn, fn in list(os.walk(REPO + 'docs/m2_top_right_cell_first_contact_evidence')) + list(os.walk(REPO + 'scripts/plateau_top_right_cell')) + list(
        os.walk(REPO + 'TurmiteLean/Highways/PlateauTopRightCell')) + list(os.walk(SP + 'trf_record')):
    for f in fn:
        p = os.path.join(dp, f)
        known.setdefault(sha(open(p, 'rb').read()), p.replace(REPO, '').replace(SP, 'SP/'))
p = REPO + 'docs/m2_top_right_cell_first_contact_instruction_verbatim.md'
known.setdefault(sha(open(p, 'rb').read()), p.replace(REPO, ''))
hexes = sorted(set(re.findall(r'\b[0-9a-f]{64}\b', t)))
unk = [h for h in hexes if h not in known and h not in figures and h not in passages]
print('(3) distinct 64-digit hexadecimal strings: %d | the sha256 of a milestone file or a run-of-record file: %d | otherwise found in the session\'s figures: %d | NEITHER: %d %s' % (
    len(hexes), sum(1 for h in hexes if h in known), sum(1 for h in hexes if h not in known and h in figures), len(unk), [u[:12] for u in unk]))
n3 = ok3 = 0
for m in re.finditer(r'^\| `([^`]+)` \| ([\d,]+) \| ([\d,]+) \| `([0-9a-f]{64})` \|$', t, flags=re.M):
    q = REPO + m.group(1); n3 += 1
    if os.path.isfile(q):
        data = open(q, 'rb').read()
        good = data.count(b'\n') == int(m.group(2).replace(',', '')) and len(data) == int(m.group(3).replace(',', '')) and sha(data) == m.group(4)
        ok3 += good
        if not good:
            print('    FILE ROW DIFFERS:', m.group(1))
    else:
        print('    FILE ROW names no file:', m.group(1))
print('    rows of the shape path | lines | bytes | sha256: %d | equal to the files now: %d' % (n3, ok3))

print('(4) the passages file (%d bytes, sha256 %s) occurs in the text: %d time(s)' % (len(passages.encode()), sha(passages.encode()), t.count(passages)))
rest = t.replace(passages, '', 1) if t.count(passages) == 1 else t
out, code = [], False
for l in t.split('\n'):
    if l.startswith('```'):
        code = not code; continue
    if not code and not l.startswith('|'):
        out.append(l)
print('(5) words: %d in all, %d outside section 5 | lines %d | longest line outside code blocks and tables: %d' % (
    len(t.split()), len(rest.split()), t.count('\n'), max(len(l) for l in out)))
heads = re.findall(r'^(#{1,3} .*)$', t, flags=re.M)
print('    headings: %s' % heads)

flat = re.sub(r'\s+', ' ', rest)
for word in ('formalis', 'independent', 'nearer', 'pushed', 'tagged', 'reachab', 'anchor', 'terminal pair', 'terminal-pair', 'base curve'):
    hits = [m.start() for m in re.finditer(word, flat, flags=re.I)]
    print('(6) "%s" outside section 5: %d' % (word, len(hits)))
    for h in hits[:12]:
        print('      ...%s...' % flat[max(0, h - 90):h + 90])
nocode = re.sub(r'```.*?```', ' ', rest, flags=re.S)
nocode = re.sub(r'`[^`\n]*`', ' ', nocode)
xs = [m.start() for m in re.finditer(r'(?<![A-Za-z0-9_])x(?![A-Za-z0-9_])', nocode)]
print('(6) the bare letter x outside section 5 and outside code: %d' % len(xs))
for h in xs[:12]:
    print('      ...%s...' % re.sub(r'\s+', ' ', nocode[max(0, h - 80):h + 80]))
print('(6) 40-digit hexadecimal strings: %s' % sorted(set(re.findall(r'\b[0-9a-f]{40}\b', t))))
print('(6) paths outside the repository: %s | e-mail shapes: %s' % (
    sorted(set(re.findall(r'(?:/Users/|/private/|~/)[^\s`)]*', t)))[:8], sorted(set(re.findall(r'[\w.+-]+@[\w-]+\.[\w.]+', t)))))
