#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): mechanical checks of the report's text against the files it
quotes. (1) the statements block against the focused run's signatures file, byte for byte; (2) the inventory block
against the focused run's declarations table and transcript (index, kind, module, name, private mark, dependencies);
(3) the table of new files against the files (bytes, sha256); (4) the quoted line of the independent inventory against
the captured run output and its line number; (5) words and the longest line outside code blocks and tables.
Reads only; writes nothing.
usage: python3 -I main_text_check.py <text> <captured verifier output>"""
import hashlib, re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EV = REPO + 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
t = open(sys.argv[1], encoding='utf-8').read()
run = open(sys.argv[2], encoding='utf-8').read().split('\n')
blocks = re.findall(r'```text\n(.*?)```', t, flags=re.S)
print('code blocks: %d' % len(blocks))
sig = open(EV + 'focused/plateau_slide_failure_theorem_statements.txt', encoding='utf-8').read()
print('(1) a code block equals the focused signatures file byte for byte: %s' % (sig in blocks))
# (2) inventory
def ident(field):
    parts = field.split('/')[1:]
    return [bytes.fromhex(p[2:]).decode() if p.startswith('s:') else p[2:] for p in parts]
rows = open(EV + 'focused/plateau_slide_failure_kernel_declarations.txt').read().split('\n')[1:-2]
trans = open(EV + 'focused/plateau_slide_failure_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
inv = next(b for b in blocks if b.startswith('i   kind'))
lines = inv.rstrip('\n').split('\n')[1:]
ok = len(lines) == len(rows) == len(trans) == 18
for l, r, tr in zip(lines, rows, trans):
    f = r.split(' ')
    name = ident(f[4]); mod = ident(f[3])[-1]
    private = name[0] == '_private'
    short = '.'.join(name[name.index('PlateauSlideFailure', 5 if private else 0) + 1:]) + (' (private)' if private else '')
    deps = tr[tr.index('[') + 1:-1] if '[' in tr else ''
    m = re.match(r'^(\d+)\s+(\S+)\s+(\S+)\s+(.*?)\s{2,}(\S.*)$', l)
    good = bool(m) and (m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)) == (f[1], f[2], mod, short, deps)
    ok &= good
    if not good:
        print('   MISMATCH: %r against %r' % (l, (f[1], f[2], mod, short, deps)))
print('(2) the 18 inventory rows equal the focused table and transcript (index, kind, module, name, private mark, dependencies): %s' % ok)
# (3) the new files
ok3 = True; n3 = 0
for m in re.finditer(r'^\| `([^`]+)` \| ([\d,]+) \| `([0-9a-f]{64})` \|$', t, flags=re.M):
    data = open(REPO + m.group(1), 'rb').read(); n3 += 1
    good = len(data) == int(m.group(2).replace(',', '')) and hashlib.sha256(data).hexdigest() == m.group(3)
    ok3 &= good
print('(3) rows of the new-files table: %d | bytes and sha256 equal the files now: %s' % (n3, ok3))
# (4) the quoted line
q = next(b for b in blocks if b.startswith('Independent kernel inventory:')).rstrip('\n')
hits = [i + 1 for i, l in enumerate(run) if l == q]
print('(4) the quoted line occurs in the captured output at line(s) %s; lines beginning "Independent kernel inventory:": %d' % (hits, sum(1 for l in run if l.startswith('Independent kernel inventory:'))))
# (5) words and lines
out, code = [], False
for l in t.split('\n'):
    if l.startswith('```'):
        code = not code; continue
    if not code and not l.startswith('|'):
        out.append(l)
print('(5) words (all text): %d | lines: %d | longest line outside code blocks and tables: %d' % (len(t.split()), t.count('\n'), max(len(l) for l in out)))
