"""Scope scan of the m6-finite-flux milestone (a read-only text check: reads files, writes nothing, computes nothing
about cells, curves or walks). Failure-exiting; its output does not depend on time, machine state or paths.

  (a) the declarations of the five new modules are exactly [D1]-[D4] and [S1]-[S51] of section 9 of the brief, each
      in the module that section assigns it, in the brief's order;
  (b) outside comments and docstrings no new module mentions a later-stage, certificate, determination, collision or
      reflection-of-cells name; ReflInvariant, blank_reflInvariant, countersIter_axis_zero, return_axis_counter_zero
      occur only in VisitFluxAxis.lean; W, returnTime, departureCount occur only in VisitFluxAxis.lean and
      VisitFluxHistory.lean;
  (c) no statement contains `L - 1`, `Nat.sub` or `Nat.pred`; the statements of [S15] and [S16] contain both boundary
      terms and (-1 : Int) ^ L; if a printed-statements file is given, the printed [S15] and [S16] do too;
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 51
      theorems equals, whitespace-normalised and with the namespace prefixes TurmiteLean.Parity. and TurmiteLean.
      removed, the type printed by the conformance run for the same block.

Usage: python3 -I scope_scan.py <brief.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
"""
import re, sys
brief, mdir = sys.argv[1], sys.argv[2]
stmts = sys.argv[3] if len(sys.argv) > 3 else None
conf = sys.argv[4] if len(sys.argv) > 4 else None
MODS = ['VisitFlux', 'VisitFluxSymbols', 'VisitFluxRuns', 'VisitFluxAxis', 'VisitFluxHistory']
problems = []
text = open(brief, encoding='utf-8').read()
sec9 = text[text.index('## 9. The fixed statements'):]
# section 9 subsections name their module: "### 9.k `Module.lean`"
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
print('(a) brief section 9: %d declarations assigned to %d modules' % (len(assign), len(set(m for _, m in assign.values()))))
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
src = {m: open('%s/%s.lean' % (mdir, m), encoding='utf-8').read() for m in MODS}
code = {m: strip_comments(src[m]) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-17s %2d declarations; equal to the brief\'s list for this module, in order: %s' % (m, len(found[m]), ok))
    if not ok:
        problems.append('(a) %s: found %s, expected %s' % (m, found[m], order[m]))
# statement texts (between "theorem name :" and the first ":=") and definition heads, outside comments
stext = {}
for m in MODS:
    for mm in re.finditer(r'^theorem ([\w.]+) : (.*?) :=', code[m], flags=re.M | re.S):
        stext[mm.group(1)] = (m, mm.group(2))
FORBIDDEN = ['H1', 'stageH1', 'Certificate', 'historyParity', 'stageRecord', 'AdmissibleChange', 'changeMask',
             'changedField', 'BlankReturnDataEq', 'OddBlankReturnDataInjective', 'DeterminedByData',
             'DeterminedByFiniteObservations', 'C2EventualRecovery', 'StoredArcState', 'RealisesArcs', 'MeetsLine',
             'reflectCell', 'reflectHalfEdge']
ONLY_AXIS = ['ReflInvariant', 'blank_reflInvariant', 'countersIter_axis_zero', 'return_axis_counter_zero']
ONLY_AXIS_HISTORY = ['W', 'returnTime', 'departureCount']
def occurs(word, s):
    return re.search(r'(?<![\w.\'])' + re.escape(word) + r'(?![\w\'])', s) is not None
for m in MODS:
    hits = [w for w in FORBIDDEN if occurs(w, code[m])]
    print('(b) %-17s forbidden names outside comments: %s' % (m, hits))
    if hits:
        problems.append('(b) %s mentions %s outside comments' % (m, hits))
    a = [w for w in ONLY_AXIS if occurs(w, code[m])]
    if a and m != 'VisitFluxAxis':
        problems.append('(b) %s mentions %s (allowed only in VisitFluxAxis.lean)' % (m, a))
    h = [w for w in ONLY_AXIS_HISTORY if occurs(w, code[m])]
    if h and m not in ('VisitFluxAxis', 'VisitFluxHistory'):
        problems.append('(b) %s mentions %s (allowed only in VisitFluxAxis.lean and VisitFluxHistory.lean)' % (m, h))
    print('(b) %-17s reflection/axis names: %s; walker/return/departure names: %s' % (m, a, h))
bad = [(n, w) for n, (m, s) in stext.items() for w in ['L - 1', 'L-1', 'Nat.sub', 'Nat.pred'] if w in s]
print('(c) statements containing L - 1, Nat.sub or Nat.pred:', bad)
if bad:
    problems.append('(c) %s' % bad)
need = {'column_visit_flux': ['⟨(j, y₀), Side.south⟩', '(-1 : Int) ^ L *', '⟨(j, y₀ + (L : Int)), Side.south⟩'],
        'row_visit_flux': ['⟨(x₀, y), Side.west⟩', '(-1 : Int) ^ L *', '⟨(x₀ + (L : Int), y), Side.west⟩']}
for n, pats in need.items():
    s = stext.get(n, ('', ''))[1]
    miss = [p for p in pats if p not in s]
    print('(c) source statement of %s contains both boundary terms and (-1 : Int) ^ L: %s' % (n, not miss))
    if miss:
        problems.append('(c) source statement of %s lacks %s' % (n, miss))
    if s != blocks.get(n, '')[1:-len(' : Prop)')]:
        problems.append('(c) source statement of %s differs from its brief block' % n)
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
    pneed = {'column_visit_flux': ['{ cell := (j, y₀), side := Side.south }', '(-1) ^ L *',
                                   '{ cell := (j, y₀ + ↑L), side := Side.south }'],
             'row_visit_flux': ['{ cell := (x₀, y), side := Side.west }', '(-1) ^ L *',
                                '{ cell := (x₀ + ↑L, y), side := Side.west }']}
    for n, pats in pneed.items():
        p = norm(printed.get(n, ''))
        miss = [q for q in pats if q not in p]
        print('(c) printed statement of %s contains both boundary terms and (-1) ^ L: %s' % (n, not miss))
        if miss:
            problems.append('(c) printed statement of %s lacks %s' % (n, miss))
    absent = [n for n in assign if n not in printed]
    print('(c) of the 55 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    if conf:
        theorems = [n for m in MODS for n in order[m] if assign[n][0].startswith('S')]
        msgs = []
        for line in open(conf, encoding='utf-8').read().split('\n'):
            if line and not line.startswith(' '):
                msgs.append(line)
            elif msgs and line.startswith(' '):
                msgs[-1] += '\n' + line
        types = [norm(t)[:-len(' : Prop')] if norm(t).endswith(' : Prop') else None for t in msgs]
        theorems_brief = [n for n in assign if assign[n][0].startswith('S')]
        theorems_brief.sort(key=lambda n: int(assign[n][0][1:]))
        print('(d) conformance messages: %d; theorems: %d' % (len(msgs), len(theorems_brief)))
        if len(msgs) != len(theorems_brief) or None in types:
            problems.append('(d) the conformance output does not consist of %d `... : Prop` messages' % len(theorems_brief))
        else:
            eq = 0
            for n, t in zip(theorems_brief, types):
                if norm(printed.get(n, '')) == t:
                    eq += 1
                else:
                    problems.append('(d) printed statement of %s differs from the conformance type' % n)
            print('(d) printed statements equal to the conformance types (normalised): %d of %d' % (eq, len(theorems_brief)))
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
