#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): mechanical checks of the report's text against the
files it quotes. (1) a code block equals the run of record's captured signatures file, byte for byte; (2) the
inventory: every declaration of the run of record's table is named in the text, and each table row of the text (a
line that starts with an index 0 to N-1 inside a code block, or a Markdown table row whose first cell is such an
index) is compared with the run of record's table and transcript (kind, name, dependencies); (3) every 64-digit
hexadecimal string of the text against the sha256 of the milestone's files and of the files the session's figures
name; every line of the shape `path | lines | bytes | sha256` against the file; (4) the sections: headings in order,
words per section and in all (the brief limits the prose words of the whole text), lines, the longest
line outside code blocks, tables and block quotations; (5) contexts of the words that the brief restricts —
everywhere: kernel-checked, independent, pushed, tagged, exists/exhibited, occurs, reachable, anchor, terminal;
the bare letter x outside code; 40-digit hexadecimal strings, paths
outside the repository, e-mail shapes, agent-id shapes; (6) the commission's sentences that the session's brief template has the text
quote (the spans of its quotation placeholders): which stand in the text, whitespace-normalised, block-quotation
marks removed, how often, and under which heading. Reads only; writes nothing.
usage: python3 -I main_text_check_neh.py <text> <figures file>"""
import hashlib, os, re, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
REC = SP + 'neh_record/focused_north_edge_history/'
t = open(sys.argv[1], encoding='utf-8').read()
figures = open(sys.argv[2], encoding='utf-8').read()
sha = lambda b: hashlib.sha256(b).hexdigest()
print('text: %d bytes, %d lines, sha256 %s' % (len(t.encode()), t.count('\n'), sha(t.encode())))

blocks = re.findall(r'```[a-z]*\n(.*?)```', t, flags=re.S)
sig = open(REC + 'plateau_north_edge_history_theorem_statements.txt', encoding='utf-8').read()
print('(1) code blocks: %d | one of them equals the run of record\'s signatures file byte for byte: %s' % (len(blocks), sig in blocks))


def ident(field):
    parts = field.split('/')[1:]
    return [bytes.fromhex(p[2:]).decode() if p.startswith('s:') else p[2:] for p in parts]


rows = open(REC + 'plateau_north_edge_history_kernel_declarations.txt', encoding='utf-8').read().split('\n')[1:-2]
trans = open(REC + 'plateau_north_edge_history_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
want = []
for r, tr in zip(rows, trans):
    f = r.split(' ')
    name = ident(f[4]); mod = ident(f[3])
    private = name[0] == '_private'
    short = '.'.join(name[len(name) - 1 - name[::-1].index('PlateauNorthEdgeHistory') + 1:])
    deps = tr[tr.index('[') + 1:tr.rindex(']')] if '[' in tr else ''
    want.append((f[1], f[2], mod[-1], short, private, deps))
print('(2) declarations in the run of record\'s table: %d (transcript lines %d)' % (len(want), len(trans)))
for w in want:
    print('      %s' % (w,))
print('    short names that occur in the text: %d of %d %s' % (sum(1 for w in want if w[3] in t), len(want), [w[3] for w in want if w[3] not in t][:6]))
cand = []
for l in t.split('\n'):
    m = re.match(r'^\|?\s*(\d{1,2})\s*\|?\s+(.*)$', l)
    if m and int(m.group(1)) < len(want) and any(w[3] in l for w in want):
        cand.append((int(m.group(1)), l))
okrows = 0
for i, l in cand:
    w = want[i]
    good = w[1] in l and w[3] in l and all(d.strip() in l for d in w[5].split(',') if d.strip()) and (('private' in l) == w[4] or not w[4])
    okrows += good
    if not good:
        print('    ROW TO LOOK AT: %r against %r' % (l[:170], w))
print('    table rows of the text that begin with an index: %d | consistent with the run of record (kind, name, dependencies): %d | indices covered: %s' % (
    len(cand), okrows, sorted(set(i for i, _ in cand)) == list(range(len(want)))))

known = {}
for top in (REPO + 'docs/m2_north_edge_history_shortest_gap_evidence', REPO + 'scripts/plateau_north_edge_history',
            REPO + 'TurmiteLean/Highways/PlateauNorthEdgeHistory', SP + 'neh_record',
            SP + 'neh_checkout/docs/m2_north_edge_history_parity_outputs'):
    for dp, dn, fn in os.walk(top):
        for f in fn:
            p = os.path.join(dp, f)
            known.setdefault(sha(open(p, 'rb').read()), p.replace(REPO, '').replace(SP, 'SP/'))
p = REPO + 'docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md'
known.setdefault(sha(open(p, 'rb').read()), p.replace(REPO, ''))
hexes = sorted(set(re.findall(r'\b[0-9a-f]{64}\b', t)))
unk = [h for h in hexes if h not in known and h not in figures]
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

# (4) sections
heads = [(m.start(), m.group(1)) for m in re.finditer(r'^(## \d+\. .*)$', t, flags=re.M)]
secs = {}
for k, (pos, h) in enumerate(heads):
    end = heads[k + 1][0] if k + 1 < len(heads) else len(t)
    secs[int(re.match(r'## (\d+)\.', h).group(1))] = t[pos:end]
print('(4) level-2 headings: %s' % [h for _, h in heads])
print('    numbers in order 1..10: %s | words per section: %s' % (sorted(secs) == list(range(1, 11)) and [int(re.match(r"## (\d+)\.", h).group(1)) for _, h in heads] == list(range(1, 11)),
                                                              {k: len(v.split()) for k, v in sorted(secs.items())}))
def prose(text):
    keep, incode = [], False
    for l in text.split('\n'):
        if l.startswith('```'):
            incode = not incode; continue
        if not incode and not l.startswith('|') and not l.startswith('>'):
            keep.append(l)
    return len(' '.join(keep).split())
print('    prose words (code blocks, tables and block quotations not counted) per section: %s' % {k: prose(v) for k, v in sorted(secs.items())})
print('    prose words in all ten sections: %d (limit of the brief: 5,400; this script tests none) | before the first heading: %d | all words of the file: %d' % (
    sum(prose(v) for v in secs.values()), len(t[:heads[0][0]].split()) if heads else 0, len(t.split())))
out, code = [], False
for l in t.split('\n'):
    if l.startswith('```'):
        code = not code; continue
    if not code and not l.startswith('|') and not l.startswith('>'):
        out.append(l)
long = [l for l in out if len(l) > 118]
print('    lines %d | longest line outside code blocks, tables and block quotations: %d | such lines over 118: %d' % (t.count('\n'), max(len(l) for l in out), len(long)))
for l in long[:8]:
    print('      LONG (%d): %s' % (len(l), l[:100]))
print('    level-3 headings: %s' % re.findall(r'^(### .*)$', t, flags=re.M))

# (5) restricted words
rest = t
def contexts(label, text, pattern, limit=40):
    flat = re.sub(r'\s+', ' ', text)
    hits = [m.start() for m in re.finditer(pattern, flat, flags=re.I)]
    print('(5) %s: %d' % (label, len(hits)))
    for h in hits[:limit]:
        print('      ...%s...' % flat[max(0, h - 95):h + 95])
contexts('"kernel-checked" in the whole text', t, r'kernel-checked')
contexts('"independent" in the whole text', t, r'independen')
for w in ('pushed', 'tagged', 'exhibit', 'occur', 'anchor', 'terminal', 'reachab', 'third party', 'supersed', 'strict-gap', 'every admissible',
          'sufficien', 'necessar', 'cannot be derived', 'not established', 'restor', 'nearer', 'almost', 'in the library', 'a theorem', 'impossible', 'paper'):
    contexts('"%s" in the whole text' % w, t, re.escape(w))
contexts('"exist" in the whole text', t, r'\bexist')
nocode = re.sub(r'```.*?```', ' ', rest, flags=re.S)
nocode = re.sub(r'`[^`\n]*`', ' ', nocode)
xs = [m.start() for m in re.finditer(r'(?<![A-Za-z0-9_])x(?![A-Za-z0-9_])', nocode)]
print('(5) the bare letter x outside code: %d' % len(xs))
for h in xs[:12]:
    print('      ...%s...' % re.sub(r'\s+', ' ', nocode[max(0, h - 80):h + 80]))
print('(5) 40-digit hexadecimal strings: %s' % sorted(set(re.findall(r'\b[0-9a-f]{40}\b', t))))
print('(5) paths outside the repository: %s | e-mail shapes: %s | agent-id shapes (a + 16 hex): %d' % (
    sorted(set(re.findall(r'(?:/Users/|/private/|~/)[^\s`)]*', t)))[:8], sorted(set(re.findall(r'[\w.+-]+@[\w-]+\.[\w.]+', t))),
    len(re.findall(r'\ba[0-9a-f]{16}\b', t))))

# (6) the commission's sentences that the brief has the text quote: the quotation spans are read from the session's
# brief template (its placeholders {{line|first words|last words}}), each span is cut from the commission's line, and
# the text is searched for it (whitespace-normalised, block-quotation marks removed)
com = open(SP + 'review_neh/commission_neh_source_copy.txt', encoding='utf-8').read().split('\n')
tpl = open(SP + 'review_neh/brief_neh_phase4_TEMPLATE.md', encoding='utf-8').read()
unq = lambda s: re.sub(r'\s+', ' ', re.sub(r'^> ?', '', s, flags=re.M))
flat6 = unq(t)
h3 = [(m.start(), m.group(1)) for m in re.finditer(r'^(#{2,3} .*)$', t, flags=re.M)]
spans, seen = [], set()
for m in re.finditer(r'\{\{(\d+)(?:\|([^|}]*)\|([^}]*))?\}\}', tpl):
    n, pre, suf = int(m.group(1)), m.group(2), m.group(3)
    line = com[n - 1]
    if pre is None:
        q = line.strip()
    else:
        a = line.index(pre); q = line[a:line.index(suf, a) + len(suf)]
    if (n, q) not in seen:
        seen.add((n, q)); spans.append((n, re.sub(r'\s+', ' ', q)))
found = 0
print('(6) quotation spans of the brief template: %d' % len(spans))
for n, body in spans:
    c = flat6.count(body)
    found += c > 0
    where = []
    for k, (pos, h) in enumerate(h3):
        end = h3[k + 1][0] if k + 1 < len(h3) else len(t)
        if unq(t[pos:end]).count(body):
            where.append(h[:28])
    if n in (32, 34, 36, 56) or c == 0:
        print('      commission line %2d | %3d chars | in the text %d time(s) | under %s | %s' % (n, len(body), c, where, body[:60]))
print('    spans found in the text at least once: %d of %d (the spans of the commission\'s lines 32, 34, 36 and 56 and every span not found are listed above)' % (found, len(spans)))
