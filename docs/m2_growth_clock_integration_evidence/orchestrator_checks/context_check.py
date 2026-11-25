#!/usr/bin/env python3
"""Orchestrator: independent check that omitting modules/declarations cannot have changed how the kept text elaborates.
(1) Full names (namespace-qualified) of every declaration of the 14 M5 source modules, split into kept / omitted
    (kept = its name is declared in the destination module of the same file name).
(2) For every omitted full name N: every 'reachable short form' s such that P ++ s = N for a namespace P that is the
    current namespace of some kept module, one of its prefixes, the root, or a namespace opened by a kept module.
    A hit = s occurs as an identifier token in the kept text of a module whose resolution path contains P.
(3) Elaboration-affecting commands in OMITTED text: instance, deriving, attribute, notation/infix/prefix/postfix,
    macro, syntax, elab, scoped, local, export, set_option, universe, variable, open, @[...] attributes.
Reads the fetched sources and the destination files under TurmiteLean/Highways only."""
import re, os, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
M = SP + '/gci_sources/m5/research/'
SRC = [('WordWalker', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean'),
       ('PrefixCertificate', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PrefixCertificate.lean'),
       ('Recurrence', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/Recurrence.lean'),
       ('PairedReturns', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PairedReturns.lean'),
       ('FourLeftFourRight', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean'),
       ('GrowthClock', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean'),
       ('AreaClock', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean'),
       ('ZeroTours', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean'),
       ('Footprint', 'LLRR-doubling-parallel-20261120/footprint/Footprint.lean'),
       ('TourStarts', 'LLRR-doubling-parallel-20261120/footprint/TourStarts.lean'),
       ('Triple', 'LLRR-doubling-parallel-20261120/footprint/Triple.lean'),
       ('DebtGrowth', 'LLRR-triple-test-20261120/proof/DebtGrowth.lean'),
       ('Clock', 'LLRR-growth-strategies-20261121/clock/Clock.lean'),
       ('EdgeClock', 'LLRR-growth-strategies-20261121/clock/EdgeClock.lean')]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom)\s+([\w.'!?]+)?")
CMD = re.compile(r"^\s*(?:@\[[^\]]*\]|(?:local |scoped )?(?:instance|notation|infix[lr]?|prefix|postfix|macro(?:_rules)?|syntax|elab(?:_rules)?)\b|attribute\b|deriving\b|export\b|set_option\b|universe\b|variable\b|open\b)")
def strip_comments(text):
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
    return '\n'.join(l.split('--')[0] for l in text.split('\n'))
def parse(text):
    """-> list of (line, kind, fullname, namespace), list of (line, namespace, opened names), commands"""
    ns, stack, decls, opens, cmds = [], [], [], [], []
    for k, line in enumerate(strip_comments(text).split('\n'), 1):
        m = re.match(r'^namespace\s+([\w.]+)', line)
        if m:
            parts = m.group(1).split('.'); stack.append(('ns', len(parts))); ns += parts; continue
        m = re.match(r'^(?:noncomputable\s+)?section\b', line)
        if m: stack.append(('sec', 0)); continue
        m = re.match(r'^end\b', line)
        if m and stack:
            kind, n = stack.pop()
            if n: ns = ns[:-n]
            continue
        m = re.match(r'^open\s+(.*)', line)
        if m: opens.append((k, '.'.join(ns), m.group(1).strip()))
        m = DECL.match(line)
        if m and m.group(2):
            decls.append((k, m.group(1), '.'.join(ns + [m.group(2)]), '.'.join(ns)))
        elif m:
            decls.append((k, m.group(1), '.'.join(ns + ['<anonymous %s line %d>' % (m.group(1), k)]), '.'.join(ns)))
        if CMD.match(line): cmds.append((k, line.strip()[:140]))
    return decls, opens, cmds
src = {}; dst = {}
for name, rel in SRC:
    src[name] = open(M + rel, encoding='utf-8').read()
    p = REPO + '/TurmiteLean/Highways/' + name + '.lean'
    dst[name] = open(p, encoding='utf-8').read() if os.path.exists(p) else None
kept_names, omitted, kept_text, kept_ns, kept_opens = set(), [], {}, {}, {}
for name, _ in SRC:
    sd, so, sc = parse(src[name])
    if dst[name] is None:
        omitted += [(name, k, kind, full) for k, kind, full, _ in sd]
        continue
    dd, do, dc = parse(dst[name])
    dn = {full for _, _, full, _ in dd}
    kept_names |= dn
    omitted += [(name, k, kind, full) for k, kind, full, _ in sd if full not in dn]
    kept_text[name] = strip_comments(dst[name])
    kept_ns[name] = sorted({n for _, _, _, n in dd})
    kept_opens[name] = do
p = REPO + '/TurmiteLean/Highways/VisitedBridge.lean'
t = open(p, encoding='utf-8').read(); dd, do, dc = parse(t)
kept_text['VisitedBridge'] = strip_comments(t); kept_ns['VisitedBridge'] = sorted({n for _, _, _, n in dd}); kept_opens['VisitedBridge'] = do
print('declarations: kept (by name) %d | omitted %d' % (len(kept_names), len(omitted)))
print('== kept modules: namespaces and open commands')
paths = {}
for name in kept_text:
    cur = kept_ns[name]
    P = set([''])
    for n in cur:
        parts = n.split('.')
        for q in range(1, len(parts) + 1): P.add('.'.join(parts[:q]))
    opened = []
    for k, n, what in kept_opens[name]:
        if '(' in what: continue            # open X (a b): only named ids — handled as tokens below
        for o in what.split():
            if o in ('in', 'hiding', 'renaming'): break
            # an opened namespace is resolved relative to the current namespace prefixes too
            cands = [o] + ['.'.join(n.split('.')[:q] + [o]) for q in range(1, len(n.split('.')) + 1)]
            opened += cands
    paths[name] = P | set(opened)
    print('   %-18s namespaces %s | opens %s' % (name, cur, [w for _, _, w in kept_opens[name]]))
TOK = re.compile(r"(?<![\w.'])([A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*)")
toks = {name: set(TOK.findall(txt)) for name, txt in kept_text.items()}
print('== omitted names by namespace')
byns = {}
for name, k, kind, full in omitted:
    byns.setdefault(full.rsplit('.', 1)[0] if '.' in full else '', []).append(full.rsplit('.', 1)[-1])
for n in sorted(byns): print('   %-55s %3d' % (n or '<root>', len(byns[n])))
print('== HITS: omitted name reachable from a kept module AND its short form used as a token there')
hits = 0
for mod, k, kind, full in omitted:
    for name in kept_text:
        for P in paths[name]:
            if P == '': short = full
            elif full.startswith(P + '.'): short = full[len(P) + 1:]
            else: continue
            first = short.split('.')[0]
            used = [t_ for t_ in toks[name] if t_ == short or t_.startswith(short + '.') or (('.' in short) and t_ == short)]
            if used:
                hits += 1
                print('   %-55s (omitted, %s line %d) reachable in %-16s via "%s" as "%s"; tokens %s' % (full, mod, k, name, P or '<root>', short, sorted(used)[:4]))
print('   total hits:', hits)
print('== elaboration-affecting commands in OMITTED modules / omitted parts (line: text)')
for name, _ in SRC:
    sd, so, sc = parse(src[name])
    if dst[name] is None:
        rows = sc
    else:
        dlines = set(l.strip() for l in dst[name].split('\n'))
        rows = [(k, l) for k, l in sc if l not in {x[:140] for x in dlines}]
    for k, l in rows: print('   %-18s %4d: %s' % (name, k, l))
