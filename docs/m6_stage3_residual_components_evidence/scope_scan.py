"""Scope scan of the m6-stage3-residual-components milestone (a read-only text check: reads files, writes nothing,
computes nothing about cells, curves, laps, walks or configurations). Failure-exiting; its output does not depend on
time, machine state or the paths given. Adapted from docs/m6_stage3_oc_witness_evidence/scope_scan.py.

  (a) the declarations of the three new modules are exactly [D1]-[D13] and [S1]-[S38] of the fixed statements file,
      each in the module the file assigns it, in the file's order (no helper);
  (b) outside comments, docstrings and import lines (a reference counted also after a dot): no numeral >= 4 follows
      `lapIter` or `visitedIter`, is the stage argument of `stageLap`, or closes a `returnTime` application; no
      numeral >= 3 is the index of `lapIter_succ'` or `visitedIter_succ'` (which would name a stage >= 4); beyond
      the brief, no numeral >= 4 follows `BlankResidualOccurrence`; neither `lapSymbols blankStage3` nor
      `lapSymbols (lapIter 3 blank)` occurs; no module mentions W, run, step, initial, departureCount, returnTime,
      stageLap, OddBlankReturnDataInjective, DeterminedByData, BlankReturnDataEq, AdmissibleChange,
      ComponentCertificate, historyParity (the brief, 4.3) or lapSymbols, CompanionCell, OnCompanion, Exchanged (the
      sealed note); StageAnchorFree occurs only in Stage3ResidualTarget.lean; no `.2.2` projection occurs in
      Stage3ResidualTarget.lean; AllLeftLoops.lean mentions no identifier beginning with blank, lapIter, visitedIter
      or tiling; and, in the WHOLE source text (comments included), no `#eval`, `#reduce`, `native_decide` or
      `decide +kernel`;
  (c) statement shape. In the module sources: every theorem statement and every definition equals its fixed block.
      If a printed-statements file is given, on the printed statements (normalised): [S35] is the universally
      quantified negation of `AllOddCornerFreeResidual (lapIter 3 blank) (visitedIter 3 blank emptyVisited) p`;
      [S36] contains StageAnchorFree, MeetsLine, AboveLine, parity and IsCornerCell; [S37] has the index 3 and [S38]
      the index 1; [S4] names both blankCore and blankRing; [S8] is an equivalence with `loopHalfEdges c`; [S10]
      quantifies over every `Side`; [S2] is `tiling (lapIter 3 blank) = allLeft`;
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 38
      theorems equals (whitespace-normalised, the prefixes TurmiteLean.Parity. and TurmiteLean. removed) the type
      printed by the conformance run for its fixed block, and the printed signature of each of the 13 definitions
      equals the type the conformance run printed for the declared type of its block;
  (e) proof dependencies in the source (the sealed note's list): [S3] uses allLeft_connected_iff and
      tiling_stage3_eq_allLeft; [S4] uses visitedIter_succ', visitedIter_two_blank and visitCount_blankStage2; [S8]
      uses stage3_connected_iff and stage3_loop_orbits; [S16] uses blank_reflInvariant and one of connected_reflect,
      connected_reflect_iff; [S30] uses stage3_witness_iff and stage3_ring_sides_covered; [S31] uses
      stage3_candidate_population; [S35] uses stage3_not_allOdd or stage3_every_component_has_even_cell; [S37] uses
      stage3_no_allOddCornerFreeResidual.

Usage: python3 -I scope_scan.py <statements_s9.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
"""
import re, sys
stmts_md, mdir = sys.argv[1], sys.argv[2]
stmts = sys.argv[3] if len(sys.argv) > 3 else None
conf = sys.argv[4] if len(sys.argv) > 4 else None
MODS = ['AllLeftLoops', 'Stage3Components', 'Stage3ResidualTarget']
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
if len(assign) != 51:
    problems.append('(a) the fixed statements file does not list 51 declarations')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
src = {m: open('%s/%s.lean' % (mdir, m), encoding='utf-8').read() for m in MODS}
code = {m: '\n'.join('' if l.startswith('import ') else l for l in strip_comments(src[m]).split('\n')) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-21s %2d declarations; equal to the fixed list for this module, in order: %s' % (m, len(found[m]), ok))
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
                     (r"(?<![\w'])lapIter_succ'\s+(\d+)", 3), (r"(?<![\w'])visitedIter_succ'\s+(\d+)", 3),
                     (r'(?<![\w\'])BlankResidualOccurrence\s+(\d+)', 4)]:
        for mm in re.finditer(pat, c):
            if int(mm.group(1)) >= lim:
                hi.append(mm.group(0))
    s3 = [w for w in ('lapSymbols blankStage3', 'lapSymbols (lapIter 3 blank)') if w in re.sub(r'\s+', ' ', c)]
    print('(b) %-21s stage indices beyond the boundary: %s; lapSymbols of the stage-3 field: %s' % (m, hi, s3))
    if hi or s3:
        problems.append('(b) %s: %s %s' % (m, hi, s3))
BALL = ['W', 'run', 'step', 'initial', 'departureCount', 'returnTime', 'stageLap', 'OddBlankReturnDataInjective',
        'DeterminedByData', 'BlankReturnDataEq', 'AdmissibleChange', 'ComponentCertificate', 'historyParity',
        'lapSymbols', 'CompanionCell', 'OnCompanion', 'Exchanged']
for m in MODS:
    lst = BALL + ([] if m == 'Stage3ResidualTarget' else ['StageAnchorFree'])
    hits = [w for w in lst if occurs(w, code[m]) or re.search(r'\.' + re.escape(w) + r'(?![\w\'])', code[m])]
    if m == 'AllLeftLoops':
        hits += sorted(set(re.findall(r'(?<![\w\'])(?:blank|lapIter|visitedIter|tiling)\w*', code[m])))
    print('(b) %-21s forbidden names outside comments, docstrings and imports: %s' % (m, hits))
    if hits:
        problems.append('(b) %s mentions %s outside comments' % (m, hits))
proj = re.findall(r'\.2\.2', code['Stage3ResidualTarget'])
print('(b) Stage3ResidualTarget  `.2.2` projections outside comments (the lookahead guard): %d' % len(proj))
if proj:
    problems.append('(b) a `.2.2` projection occurs in Stage3ResidualTarget.lean (lookahead guard)')
for m in MODS:
    ev = [w for w in ('#eval', '#reduce', 'native_decide', 'decide +kernel', '+kernel') if w in src[m]]
    print('(b) %-21s #eval / #reduce / native_decide / decide +kernel anywhere in the source: %s' % (m, ev))
    if ev:
        problems.append('(b) %s contains %s' % (m, ev))
# (c) statement shape in the sources
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their fixed blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the fixed blocks: %s' % diff)
if len(stext) != 38:
    problems.append('(c) %d theorem statements parsed, expected 38' % len(stext))
ddiff = []
for n in assign:
    if lab_of[n].startswith('D'):
        m, chunk = spans[n]
        if chunk.rstrip('\n').rstrip() != blocks[n].rstrip():
            ddiff.append(n)
print('(c) source definitions differing from their fixed blocks: %s (of 13)' % ddiff)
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
    print('(c) of the 51 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    checks = []
    checks.append(('[S35] is the universally quantified negation of the target at stage 3',
                   P[name_of['S35']] == '∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 3 blank) '
                                        '(visitedIter 3 blank emptyVisited) p'))
    checks.append(('[S36] contains StageAnchorFree, MeetsLine, AboveLine, parity and IsCornerCell',
                   all(occurs(w, P[name_of['S36']]) for w in ('StageAnchorFree', 'MeetsLine', 'AboveLine', 'parity', 'IsCornerCell'))
                   and P[name_of['S36']].startswith('∀ (p : LatticeHalfEdge), ¬(')))
    checks.append(('[S37] has the index 3', P[name_of['S37']] == '∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 3 p'))
    checks.append(('[S38] has the index 1', P[name_of['S38']] == '∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 1 p'))
    checks.append(('[S4] names both blankCore and blankRing',
                   'visitedIter 3 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing' in P[name_of['S4']]))
    checks.append(('[S8] is an equivalence with loopHalfEdges c', P[name_of['S8']].endswith('↔ q ∈ loopHalfEdges c')))
    checks.append(('[S10] quantifies over every Side', '∀ (s : Side), ∃ c' in P[name_of['S10']]))
    checks.append(('[S2] is tiling (lapIter 3 blank) = allLeft', P[name_of['S2']] == 'tiling (lapIter 3 blank) = allLeft'))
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
dep = [('S3', [r'\ballLeft_connected_iff\b', r'\btiling_stage3_eq_allLeft\b']),
       ('S4', [r"(?<![\w'])visitedIter_succ'(?![\w'])", r'\bvisitedIter_two_blank\b', r'\bvisitCount_blankStage2\b']),
       ('S8', [r'\bstage3_connected_iff\b', r'\bstage3_loop_orbits\b']),
       ('S16', [r'\bblank_reflInvariant\b', r'\bconnected_reflect(?:_iff)?\b']),
       ('S30', [r'\bstage3_witness_iff\b', r'\bstage3_ring_sides_covered\b']),
       ('S31', [r'\bstage3_candidate_population\b']),
       ('S35', [r'\bstage3_not_allOdd\b|\bstage3_every_component_has_even_cell\b']),
       ('S37', [r'\bstage3_no_allOddCornerFreeResidual\b'])]
for lab, pats in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [p for p in pats if not re.search(p, pr)]
    shown = [p.replace('\\b', '').replace("(?<![\\w'])", '').replace("(?![\\w'])", '') for p in pats]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, shown, not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, [p.replace('\\b', '') for p in miss]))
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
