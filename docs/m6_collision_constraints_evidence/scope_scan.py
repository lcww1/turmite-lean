"""Scope scan of the m6-collision-constraints milestone (a read-only text check: reads files, writes nothing, computes
nothing about cells, curves, walks, label changes or configurations). Failure-exiting; its output does not depend on
time, machine state or the paths given. Adapted from docs/m6_finite_flux_evidence/scope_scan.py.

  (a) the declarations of the four new modules are exactly [D1]-[D10] and [S1]-[S48] of section 9 of the brief,
      each in the module that section assigns it, in the brief's order (no helper beyond section 9);
  (b) outside comments, docstrings and import lines (module paths), with a reference counted also after a dot (so a
      field access such as `h.gamma_zero` counts): ChangeSymbols.lean mentions none of AdmissibleChange,
      Certificate, ReflInvariant, blank, lapIter, visitedIter, historyParity, BlankReturnDataEq, W, returnTime,
      MaximalColumnRun, MaximalRowRun; ChangeLabelBalance.lean and ChangeParityCount.lean mention none of
      Certificate, ReflInvariant, blank, lapIter, visitedIter, historyParity, BlankReturnDataEq, W, returnTime,
      gamma_zero, next_gamma_zero, companion_zero; no new module mentions OddBlankReturnDataInjective,
      DeterminedByData, DeterminedByFiniteObservations, C2EventualRecovery, stageH1, departureCount, reflectCell,
      reflectHalfEdge, MeetsLine, GammaCell, CompanionCell, CurveConnected; W and returnTime occur only inside the
      declarations [S43] and [S44] (statement and proof);
  (c) statement shape. In the module sources: every theorem statement equals its brief block; no statement contains
      `L - 1`, `Nat.sub` or `Nat.pred`; [D6], [D7] contain the bothArcs count. If a printed-statements file is
      given, on the printed statements (normalised): [S4] is `changedField - σ = changeContribution` with the changed
      field first; [S12], [S13] contain both boundary terms and (-1) ^ L; [S14], [S15] contain both zero-boundary
      hypotheses, [S16], [S17] both unvisited-boundary hypotheses; [S41]-[S44] have before the run hypothesis exactly
      the premises r < s, r % 2 = 1, s % 2 = 1, BlankReturnDataEq r s and mention neither AdmissibleChange nor
      changedField nor an equation of visited sets; [S45]-[S48] end with the field identity AND the conjunct
      `visitedIter s blank emptyVisited = visitedIter r blank emptyVisited`;
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 48
      theorems equals (whitespace-normalised, namespace prefixes TurmiteLean.Parity. and TurmiteLean. removed) the
      type printed by the conformance run for its brief block, and the printed signature of each of the 10
      definitions equals the arrow type the conformance run printed for the binders of its brief block;
  (e) proof dependencies in the source: the proof of [S38] applies column_run_symbol_balance at r AND at s, that of
      [S39] row_run_symbol_balance at r AND at s; the proofs of [S41], [S42] use collision_change_data and [S38],
      [S39]; the proofs of [S47], [S48] use [S35], [S36] and [S45], [S46].

Usage: python3 -I scope_scan.py <brief.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
"""
import re, sys
brief, mdir = sys.argv[1], sys.argv[2]
stmts = sys.argv[3] if len(sys.argv) > 3 else None
conf = sys.argv[4] if len(sys.argv) > 4 else None
MODS = ['ChangeSymbols', 'ChangeLabelBalance', 'ChangeParityCount', 'CollisionRunConstraints']
problems = []
text = open(brief, encoding='utf-8').read()
sec9 = text[text.index('## 9. The fixed statements'):]
assign = {}
order = {m: [] for m in MODS}
parts = re.split(r'\n### 9\.\d+ `([A-Za-z]+)\.lean`', sec9)
for k in range(1, len(parts), 2):
    mod, body = parts[k], parts[k + 1]
    for lab, name in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', body):
        assign[name] = (lab, mod)
        order[mod].append(name)
blocks = dict((name, body) for lab, name, body in
              re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S))
lab_of = {n: assign[n][0] for n in assign}
name_of = {assign[n][0]: n for n in assign}
print('(a) brief section 9: %d declarations assigned to %d modules' % (len(assign), len(set(m for _, m in assign.values()))))
if len(assign) != 58:
    problems.append('(a) section 9 does not list 58 declarations')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
src = {m: open('%s/%s.lean' % (mdir, m), encoding='utf-8').read() for m in MODS}
code = {m: '\n'.join('' if l.startswith('import ') else l for l in strip_comments(src[m]).split('\n')) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-24s %2d declarations; equal to the brief\'s list for this module, in order: %s' % (m, len(found[m]), ok))
    if not ok:
        problems.append('(a) %s: found %s, expected %s' % (m, found[m], order[m]))
# declaration spans in the comment-stripped code (from the declaration line to the next one)
spans = {}
for m in MODS:
    lines = code[m].split('\n')
    starts = [k for k, l in enumerate(lines) if gen.match(l)]
    for n, k in enumerate(starts):
        end = starts[n + 1] if n + 1 < len(starts) else len(lines)
        chunk = '\n'.join(lines[k:end]).split('\nend TurmiteLean.Parity')[0]
        spans[gen.match(lines[k]).group(1)] = (m, chunk)
stext, ptext = {}, {}
for name, (m, chunk) in spans.items():
    mm = re.match(r'^theorem ([\w.]+) : (.*?) :=(.*)$', chunk, flags=re.S)
    if mm:
        stext[name] = mm.group(2)
        ptext[name] = mm.group(3)
def occurs(word, s):
    return re.search(r'(?<![\w\'])' + re.escape(word) + r'(?![\w\'])', s) is not None
B1 = ['AdmissibleChange', 'Certificate', 'ReflInvariant', 'blank', 'lapIter', 'visitedIter', 'historyParity',
      'BlankReturnDataEq', 'W', 'returnTime', 'MaximalColumnRun', 'MaximalRowRun']
B23 = ['Certificate', 'ReflInvariant', 'blank', 'lapIter', 'visitedIter', 'historyParity', 'BlankReturnDataEq', 'W',
       'returnTime', 'gamma_zero', 'next_gamma_zero', 'companion_zero']
BALL = ['OddBlankReturnDataInjective', 'DeterminedByData', 'DeterminedByFiniteObservations', 'C2EventualRecovery',
        'stageH1', 'departureCount', 'reflectCell', 'reflectHalfEdge', 'MeetsLine', 'GammaCell', 'CompanionCell',
        'CurveConnected']
for m in MODS:
    lst = (B1 if m == 'ChangeSymbols' else B23 if m in ('ChangeLabelBalance', 'ChangeParityCount') else []) + BALL
    hits = [w for w in lst if occurs(w, code[m])]
    print('(b) %-24s forbidden names outside comments, docstrings and imports: %s' % (m, hits))
    if hits:
        problems.append('(b) %s mentions %s outside comments' % (m, hits))
    allowed = ('collision_column_run_constraint_at_returns', 'collision_row_run_constraint_at_returns')
    rest = code[m]
    for n in allowed:
        if n in spans and spans[n][0] == m:
            rest = rest.replace(spans[n][1], '')
    for w in ('W', 'returnTime'):
        inside = [n for n in allowed if n in spans and spans[n][0] == m and occurs(w, spans[n][1])]
        if occurs(w, rest):
            problems.append('(b) %s occurs in %s outside [S43], [S44]' % (w, m))
        if inside:
            print('(b) %-24s %s occurs in %s and nowhere else outside comments: %s' % (m, w, inside, not occurs(w, rest)))
bad = [(n, w) for n, s in stext.items() for w in ['L - 1', 'L-1', 'Nat.sub', 'Nat.pred'] if w in s]
print('(c) source statements containing L - 1, Nat.sub or Nat.pred:', bad)
if bad:
    problems.append('(c) %s' % bad)
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their brief blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the brief: %s' % diff)
for n in ('columnChangeCount', 'rowChangeCount'):
    s = spans.get(n, ('', ''))[1]
    okb = 'positionCount L (fun a => bothArcs δ' in s
    print('(c) source definition %s contains the bothArcs count: %s' % (n, okb))
    if not okb:
        problems.append('(c) %s lacks the bothArcs count' % n)
def norm(s):
    s = s.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
    return re.sub(r'\s+', ' ', s).strip()
INTERFACE = '∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) '
VISCONJ = '∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited'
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
    print('(c) of the 58 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    checks = []
    checks.append(('[S4] changed field first, then the original field, equal to changeContribution',
                   re.fullmatch(r'∀ \(σ : SymbolField\) \(δ : Labels\) \(x : Cell\), ↑↑\(changedField σ δ x\) - ↑↑\(σ x\) = '
                                r'changeContribution σ δ x', P[name_of['S4']]) is not None))
    checks.append(('[S12] both boundary terms and (-1) ^ L',
                   all(q in P[name_of['S12']] for q in ['{ cell := (j, y₀), side := Side.south }', '- (-1) ^ L *',
                                                         '{ cell := (j, y₀ + ↑L), side := Side.south }'])))
    checks.append(('[S13] both boundary terms and (-1) ^ L',
                   all(q in P[name_of['S13']] for q in ['{ cell := (x₀, y), side := Side.west }', '- (-1) ^ L *',
                                                         '{ cell := (x₀ + ↑L, y), side := Side.west }'])))
    checks.append(('[S14] both zero-boundary hypotheses',
                   all(q in P[name_of['S14']] for q in ['δ { cell := (j, y₀), side := Side.south } = 0 →',
                                                         'δ { cell := (j, y₀ + ↑L), side := Side.south } = 0 →'])))
    checks.append(('[S15] both zero-boundary hypotheses',
                   all(q in P[name_of['S15']] for q in ['δ { cell := (x₀, y), side := Side.west } = 0 →',
                                                         'δ { cell := (x₀ + ↑L, y), side := Side.west } = 0 →'])))
    checks.append(('[S16] both unvisited-boundary hypotheses',
                   all(q in P[name_of['S16']] for q in ['V (j, y₀ - 1) = false →', 'V (j, y₀ + ↑L) = false →'])))
    checks.append(('[S17] both unvisited-boundary hypotheses',
                   all(q in P[name_of['S17']] for q in ['V (x₀ - 1, y) = false →', 'V (x₀ + ↑L, y) = false →'])))
    for lab in ('S41', 'S42', 'S43', 'S44'):
        p = P[name_of[lab]]
        run = 'MaximalColumnRun' if lab in ('S41', 'S43') else 'MaximalRowRun'
        head = p.split(run, 1)[0] if run in p else ''
        coords = '(j y₀ : Int), ' if lab in ('S41', 'S43') else '(x₀ y : Int), '
        okp = head == INTERFACE + coords
        okm = ('AdmissibleChange' not in p and 'changedField' not in p
               and re.search(r'visitedIter \w+ blank emptyVisited = visitedIter|\.visited = ', p) is None)
        checks.append(('[%s] exactly the four interface premises before the run hypothesis' % lab, okp))
        checks.append(('[%s] no AdmissibleChange, changedField or visited-set equation anywhere' % lab, okm))
    for lab in ('S45', 'S46', 'S47', 'S48'):
        p = P[name_of[lab]]
        okv = p.endswith('lapIter s blank = changedField (lapIter r blank) δ ' + VISCONJ)
        checks.append(('[%s] ends with the field identity and the same-visited-set conjunct' % lab, okv))
    bad = [n for n in assign if re.search(r'L - 1|Nat\.sub|Nat\.pred', P[n])]
    checks.append(('no printed statement contains L - 1, Nat.sub or Nat.pred (found: %s)' % bad, not bad))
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
                    problems.append('(d) printed signature of %s differs from the arrow type of its brief block' % n)
            print('(d) printed definition signatures equal to the arrow types of their brief blocks: %d of %d' % (eqd, len(defs)))
dep = [('S38', [r'\bcolumn_run_symbol_balance r\b', r'\bcolumn_run_symbol_balance s\b']),
       ('S39', [r'\brow_run_symbol_balance r\b', r'\brow_run_symbol_balance s\b']),
       ('S41', [r'\bcollision_change_data\b', r'\bcolumn_run_change_balance_of_returns\b']),
       ('S42', [r'\bcollision_change_data\b', r'\brow_run_change_balance_of_returns\b']),
       ('S47', [r'\bcolumn_run_change_sum_of_parity_one\b', r'\bcolumn_run_excludes_changed_return_of_sum\b']),
       ('S48', [r'\brow_run_change_sum_of_parity_one\b', r'\brow_run_excludes_changed_return_of_sum\b'])]
for lab, pats in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [p for p in pats if not re.search(p, pr)]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, [p.replace('\\b', '') for p in pats], not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, [p.replace('\\b', '') for p in miss]))
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
