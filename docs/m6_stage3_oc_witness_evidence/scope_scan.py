"""Scope scan of the m6-stage3-oc-witness milestone (a read-only text check: reads files, writes nothing, computes
nothing about cells, curves, laps, walks or configurations). Failure-exiting; its output does not depend on time,
machine state or the paths given. Adapted from docs/m6_collision_constraints_evidence/scope_scan.py.

  (a) the declarations of the three new modules are exactly [D1]-[D7] and [S1]-[S41] of the fixed statements file,
      each in the module the file assigns it, in the file's order (no helper);
  (b) outside comments, docstrings and import lines (with a reference counted also after a dot): no numeral >= 4
      follows `lapIter` or `visitedIter`, is the stage argument of `stageLap`, or closes a `returnTime` application
      (and, beyond the brief, no numeral >= 3 is the index of `lapIter_succ'` or `visitedIter_succ'`, which would
      name stage >= 4); neither `lapSymbols blankStage3` nor `lapSymbols (lapIter 3 blank)` occurs; LapTrace.lean
      mentions none of blank, lapIter, visitedIter, W, returnTime and no name beginning with blankStage;
      BlankEarlyStages.lean mentions none of W, returnTime, stageLap; no module mentions run, step, initial,
      departureCount, OddBlankReturnDataInjective, DeterminedByData, BlankReturnDataEq, StageAnchorFree,
      AdmissibleChange, ComponentCertificate, historyParity; W and returnTime occur only inside the declarations
      [S33]-[S35] (statement and proof);
  (c) statement shape. In the module sources: every theorem statement equals its fixed block. If a
      printed-statements file is given, on the printed statements (normalised): [S28] contains
      `parity (lapIter 3 blank (-1, 1)) = 1 ∧ ¬GammaCell (lapIter 3 blank) (-1, 1)`; [S29] and [S30] are
      existentials with both conjuncts; [S26] quantifies over every `Side`; [S19]-[S21] have `lapIter k blank` on the
      left for k = 1, 2, 3; [S10] has length 20 and [S8], [S9], [S11] length 4;
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 41
      theorems equals (whitespace-normalised, the prefixes TurmiteLean.Parity. and TurmiteLean. removed) the type
      printed by the conformance run for its fixed block, and the printed signature of each of the 7 definitions
      equals the type the conformance run printed for the declared type of its block;
  (e) proof dependencies in the source: the proofs of [S8]-[S11] use exists_lap_of_first_return; those of
      [S12]-[S15] use visitCount_eq_count_of_first_return; [S21] uses lapSymbols_blankStage2; [S27] (or a lemma it
      calls among the new declarations) uses gammaCell_iff or visitCount_zero_iff; [S35] uses W_returnTime_symbols
      and returnTime_three_blank.

Usage: python3 -I scope_scan.py <statements_s9.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
"""
import re, sys
stmts_md, mdir = sys.argv[1], sys.argv[2]
stmts = sys.argv[3] if len(sys.argv) > 3 else None
conf = sys.argv[4] if len(sys.argv) > 4 else None
MODS = ['LapTrace', 'BlankEarlyStages', 'Stage3Witness']
problems = []
text = open(stmts_md, encoding='utf-8').read()
sec9 = text[text.index('## 9. The fixed statements'):]
assign = {}
order = {m: [] for m in MODS}
parts = re.split(r'\n### 9\.\d+ `([A-Za-z0-9]+)\.lean`', sec9)
for k in range(1, len(parts), 2):
    mod, body = parts[k], parts[k + 1]
    for lab, name in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', body):
        assign[name] = (lab, mod)
        order[mod].append(name)
blocks = dict((name, body) for lab, name, body in
              re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S))
lab_of = {n: assign[n][0] for n in assign}
name_of = {assign[n][0]: n for n in assign}
print('(a) fixed statements file: %d declarations assigned to %d modules' % (len(assign), len(set(m for _, m in assign.values()))))
if len(assign) != 48:
    problems.append('(a) the fixed statements file does not list 48 declarations')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
src = {m: open('%s/%s.lean' % (mdir, m), encoding='utf-8').read() for m in MODS}
code = {m: '\n'.join('' if l.startswith('import ') else l for l in strip_comments(src[m]).split('\n')) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-18s %2d declarations; equal to the fixed list for this module, in order: %s' % (m, len(found[m]), ok))
    if not ok:
        problems.append('(a) %s: found %s, expected %s' % (m, found[m], order[m]))
spans = {}
for m in MODS:
    lines = code[m].split('\n')
    starts = [k for k, l in enumerate(lines) if gen.match(l)]
    for n, k in enumerate(starts):
        end = starts[n + 1] if n + 1 < len(starts) else len(lines)
        chunk = '\n'.join(lines[k:end]).split('\nend TurmiteLean.Parity')[0]
        chunk = re.sub(r'\nset_option [^\n]*\s*$', '', chunk)
        spans[gen.match(lines[k]).group(1)] = (m, chunk)
stext, ptext = {}, {}
for name, (m, chunk) in spans.items():
    mm = re.match(r'^theorem ([\w.]+) : (.*?) :=(.*)$', chunk, flags=re.S)
    if mm:
        stext[name] = mm.group(2)
        ptext[name] = mm.group(3)
def occurs(word, s):
    return re.search(r'(?<![\w\'])' + re.escape(word) + r'(?![\w\'])', s) is not None
# (b) the evaluation boundary in the text
for m in MODS:
    c = code[m]
    hi = []
    for pat, lim in [(r'(?<![\w\'])lapIter\s+(\d+)', 4), (r'(?<![\w\'])visitedIter\s+(\d+)', 4),
                     (r'(?<![\w\'])stageLap\s+\S+\s+\S+\s+(\d+)', 4), (r'(?<![\w\'])returnTime\s+\S+\s+\S+\s+(\d+)', 4),
                     (r"(?<![\w'])lapIter_succ'\s+(\d+)", 3), (r"(?<![\w'])visitedIter_succ'\s+(\d+)", 3)]:
        for mm in re.finditer(pat, c):
            if int(mm.group(1)) >= lim:
                hi.append(mm.group(0))
    s3 = [w for w in ('lapSymbols blankStage3', 'lapSymbols (lapIter 3 blank)') if w in re.sub(r'\s+', ' ', c)]
    print('(b) %-18s stage indices beyond the boundary: %s; lapSymbols of the stage-3 field: %s' % (m, hi, s3))
    if hi or s3:
        problems.append('(b) %s: %s %s' % (m, hi, s3))
BLT = ['blank', 'lapIter', 'visitedIter', 'W', 'returnTime']
BBE = ['W', 'returnTime', 'stageLap']
BALL = ['run', 'step', 'initial', 'departureCount', 'OddBlankReturnDataInjective', 'DeterminedByData',
        'BlankReturnDataEq', 'StageAnchorFree', 'AdmissibleChange', 'ComponentCertificate', 'historyParity']
for m in MODS:
    lst = (BLT if m == 'LapTrace' else BBE if m == 'BlankEarlyStages' else []) + BALL
    hits = [w for w in lst if occurs(w, code[m]) or re.search(r'\.' + re.escape(w) + r'(?![\w\'])', code[m])]
    if m == 'LapTrace' and re.search(r'(?<![\w\'])blankStage\w*', code[m]):
        hits.append('blankStage...')
    print('(b) %-18s forbidden names outside comments, docstrings and imports: %s' % (m, hits))
    if hits:
        problems.append('(b) %s mentions %s outside comments' % (m, hits))
allowed = [name_of['S33'], name_of['S34'], name_of['S35']]
for m in MODS:
    rest = code[m]
    for n in allowed:
        if n in spans and spans[n][0] == m:
            rest = rest.replace(spans[n][1], '')
    for w in ('W', 'returnTime'):
        inside = [n for n in allowed if n in spans and spans[n][0] == m and occurs(w, spans[n][1])]
        outside = occurs(w, rest)
        if outside:
            problems.append('(b) %s occurs in %s outside [S33]-[S35]' % (w, m))
        if inside or outside:
            print('(b) %-18s %s occurs inside %s; outside [S33]-[S35]: %s' % (m, w, inside, outside))
# (c) statement shape in the sources
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their fixed blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the fixed blocks: %s' % diff)
ddiff = []
for n in assign:
    if lab_of[n].startswith('D'):
        m, chunk = spans[n]
        if chunk.rstrip('\n').rstrip() != blocks[n].rstrip():
            ddiff.append(n)
print('(c) source definitions differing from their fixed blocks: %s (of 7)' % ddiff)
if ddiff:
    problems.append('(c) source definitions differ from the fixed blocks: %s' % ddiff)
def norm(s):
    s = s.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
    return re.sub(r'\s+', ' ', s).strip()
if stmts:
    printed = {}
    cur = None
    for line in open(stmts, encoding='utf-8').read().split('\n'):
        mm = re.match(r'^@?TurmiteLean\.Parity\.([\w.\']+) : (.*)$', line)
        if mm:
            cur = mm.group(1)
            printed[cur] = mm.group(2)
        elif cur is not None and (line.startswith(' ') or line == ''):
            printed[cur] += '\n' + line
        else:
            cur = None
    P = {n: norm(printed.get(n, '')) for n in assign}
    absent = [n for n in assign if n not in printed]
    print('(c) of the 48 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    checks = []
    checks.append(('[S28] contains the witness target with both conjuncts',
                   'parity (lapIter 3 blank (-1, 1)) = 1 ∧ ¬GammaCell (lapIter 3 blank) (-1, 1)' in P[name_of['S28']]))
    checks.append(('[S29] is the stage-3 existential with both conjuncts',
                   P[name_of['S29']] == '∃ w, parity (lapIter 3 blank w) = 1 ∧ ¬GammaCell (lapIter 3 blank) w'))
    checks.append(('[S30] is the (OC) existential over k and w with both conjuncts',
                   P[name_of['S30']] == '∃ k w, parity (lapIter k blank w) = 1 ∧ ¬GammaCell (lapIter k blank) w'))
    checks.append(('[S26] quantifies over every Side',
                   P[name_of['S26']] == '∀ (s : Side), ¬OnGamma (lapIter 3 blank) { cell := (-1, 1), side := s }'))
    for lab, k, f in (('S19', 1, 'blankStage1'), ('S20', 2, 'blankStage2'), ('S21', 3, 'blankStage3')):
        checks.append(('[%s] has lapIter %d blank on the left' % (lab, k), P[name_of[lab]] == 'lapIter %d blank = %s' % (k, f)))
    for lab, f, L in (('S8', 'blank', 4), ('S9', 'blankStage1', 4), ('S10', 'blankStage2', 20), ('S11', 'blankStage3', 4)):
        checks.append(('[%s] printed `∃ lap, lap.length = %d` (the binder type Lap %s is not printed; it is checked by '
                       'the source comparison and the conformance example)' % (lab, L, f),
                       P[name_of[lab]] == '∃ lap, lap.length = %d' % L))
    for label, okc in checks:
        print('(c) printed: %s: %s' % (label, okc))
        if not okc:
            problems.append('(c) printed: %s' % label)
    if conf:
        msgs = []
        for line in open(conf, encoding='utf-8').read().split('\n'):
            if line and not line.startswith(' '):
                msgs.append(line)
            elif msgs and line.startswith(' '):
                msgs[-1] += '\n' + line
        theorems = sorted([n for n in assign if lab_of[n].startswith('S')], key=lambda n: int(lab_of[n][1:]))
        defs = sorted([n for n in assign if lab_of[n].startswith('D')], key=lambda n: int(lab_of[n][1:]))
        want = len(theorems) + len(defs)
        print('(d) conformance messages: %d; theorems: %d; definitions: %d' % (len(msgs), len(theorems), len(defs)))
        if len(msgs) != want:
            problems.append('(d) the conformance output does not consist of %d messages' % want)
        else:
            eq = 0
            for n, t in zip(theorems, msgs[:len(theorems)]):
                tt = norm(t)
                if tt.endswith(' : Prop') and P[n] == tt[:-len(' : Prop')]:
                    eq += 1
                else:
                    problems.append('(d) printed statement of %s differs from the conformance type' % n)
            print('(d) printed theorem statements equal to the conformance types (normalised): %d of %d' % (eq, len(theorems)))
            eqd = 0
            for n, t in zip(defs, msgs[len(theorems):]):
                tt = norm(t)
                if tt.endswith(' : Type') and P[n] == tt[:-len(' : Type')]:
                    eqd += 1
                else:
                    problems.append('(d) printed signature of %s differs from the declared type of its block' % n)
            print('(d) printed definition signatures equal to the declared types of their blocks: %d of %d' % (eqd, len(defs)))
# (e) proof dependencies
dep = [(lab, [r'\bexists_lap_of_first_return\b']) for lab in ('S8', 'S9', 'S10', 'S11')]
dep += [(lab, [r'\bvisitCount_eq_count_of_first_return\b']) for lab in ('S12', 'S13', 'S14', 'S15')]
dep += [('S21', [r'\blapSymbols_blankStage2\b']), ('S35', [r'\bW_returnTime_symbols\b', r'\breturnTime_three_blank\b'])]
for lab, pats in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [p for p in pats if not re.search(p, pr)]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, [p.replace('\\b', '') for p in pats], not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, [p.replace('\\b', '') for p in miss]))
n27 = name_of['S27']
via = [n27] + [k for k in ptext if k != n27 and re.search(r'\b' + re.escape(k) + r'\b', ptext.get(n27, ''))]
ok27 = [k for k in via if re.search(r'\bgammaCell_iff\b|\bvisitCount_zero_iff\b', ptext.get(k, ''))]
print('(e) [S27] %s, or a new declaration its proof calls, uses gammaCell_iff or visitCount_zero_iff: %s (in %s)'
      % (n27, bool(ok27), ok27))
if not ok27:
    problems.append('(e) [S27] uses neither gammaCell_iff nor visitCount_zero_iff')
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
