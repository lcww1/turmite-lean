"""Evaluation-site listing (step 5 of the brief) of the m6-stage11-residual-components milestone. Reads the two placed
modules only (no Lean is run, nothing about cells or curves is computed); writes the listing to the path given; exit 0 iff
every check holds. Adapted by this milestone's agent from the m6-stage9-residual-components agent's evaluation_sites.py.

Part 1: every line of the new modules containing `decide`, `rfl`, `show`, `unfold`, `simp`, `set_option` (and, beyond
the brief's list, `subst`) outside comments and docstrings, with its module, line number and the declaration it belongs
to (a `set_option ... in` line belongs to the declaration that follows it), and the goal or role of each occurrence. The
goals were read from the proof source by the agent and are written in the table GOALS below; the script checks that every
declaration has exactly as many listed goals as its source has `decide` occurrences, and lists the other tokens.
Part 2: every line where a hypothesis of type `AllOddCornerFreeResidual ...`, `BlankResidualOccurrence ...` or
`StageAnchorFree ...` occurs -- a statement whose type contains it, or a hypothesis introduced, destructured, projected or
applied -- with exactly which components are used there. The table SITES below names, per declaration, the line patterns;
the script checks that each pattern matches exactly one code line of its declaration and that EVERY code line of the new
modules that mentions one of the listed hypothesis names (as a whole word) or one of the three predicate names is in the
table. Projections: it also lists every numeric projection (`.1`, `.2`, `.2.1`, ...) in the code and fails on a `.2.2`.
Usage: python3 -I evaluation_sites.py <out file>"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['BlankStage1011', 'Stage11ResidualTarget']
out = sys.argv[1]
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def lap_facts(f, L):
    return ['0 < %d' % L, 'itinerary %s %d = axisEdge (closure)' % (f, L),
            '∀ m, m < %d → 0 < m → itinerary %s m ≠ axisEdge (first return)' % (L, f)]
def count_facts(f, L, tr):
    return lap_facts(f, L) + ['(List.range %d).map (fun k => (itinerary %s k).cell) = %s.map HalfEdge.cell (the cell list '
                              'of one period)' % (L, f, tr)]
INCL = '∀ y, y ∈ %s → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)'
GOALS = {
    'lapSymbols_blankStage9': ['(3 : Symbol) + increment 1 = 0 (a cell of blankEast)',
                               '(2 : Symbol) + increment 0 = 2 (a core cell off blankEast)',
                               '(2 : Symbol) + increment 0 = 2 (a ring cell off blankEast)',
                               '(0 : Symbol) + increment 0 = 0 (any other cell)'],
    'itinerary_blankStage10_trace': ['the whole statement: indices 0-44 of the frozen itinerary of blankStage10 equal '
                                     'blankLap10Trace ++ [axisEdge]'],
    'exists_lap_blankStage10': lap_facts('blankStage10', 44),
    'visitCount_blankStage10': count_facts('blankStage10', 44, 'blankLap10Trace'),
    'lapSymbols_blankStage10': ['∀ y, y ∈ blankLap10Trace.map HalfEdge.cell → blankStage10 y + increment '
                                '((blankLap10Trace.map HalfEdge.cell).count y) = blankStage11 y (closed over the list)']
                               + [INCL % l for l in ('blankEast', 'blankCore', 'blankRing', 'blankThree11', 'blankTwo11',
                                                     'blankOne11')]
                               + ['(0 : Symbol) + increment 0 = 0 (a cell off the cell list of the period)'],
    'itinerary_blankStage11_trace': ['the whole statement: indices 0-20 of the frozen itinerary of blankStage11 equal '
                                     'blankStage11Trace ++ [axisEdge]'],
    'exists_lap_blankStage11': lap_facts('blankStage11', 20),
    'visitCount_blankStage11': count_facts('blankStage11', 20, 'blankStage11Trace'),
    'visitedIter_ten_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 9 blank) x)` of the definition of '
                              'lapVisited, written out in the `show`',
                              '∀ y, y ∈ blankEast → y ∈ blankCore ∨ y ∈ blankRing (closed over the list)'],
    'visitedIter_eleven_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 10 blank) x)` of the definition '
                                 'of lapVisited, written out in the `show`'],
    'stage11_odd_iff': ['parity 3 = 1 (a cell of blankThree11)',
                        '∀ y, y ∈ blankTwo11 → y ∉ blankOne11 (closed over the list)',
                        '¬ parity 2 = 1 (a cell of blankTwo11)', 'parity 1 = 1 (a cell of blankOne11)',
                        '¬ parity 0 = 1 (any other cell)'],
    'stage11_odd_off_iff': ['∀ y, y ∈ blankThree11 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11 (closed)',
                            '∀ y, y ∈ blankOne11 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11 (closed)',
                            '∀ y, y ∈ blankOff11 → (y ∈ blankThree11 ∨ y ∈ blankOne11) ∧ ¬ y ∈ blankStage11Trace.map '
                            'HalfEdge.cell (closed)'],
    'stage11Nearby_even': ['∀ y, y ∈ blankOff11 → ∃ q, q ∈ stage11Nearby ⟨y, Side.%s⟩ ∧ parity (blankStage11 q.cell) = 0 '
                           '(closed over the list; the frozen stage-11 tiling at explicit half-edges)' % s
                           for s in ('north', 'east', 'south', 'west')],
    'stage11_no_allOddCornerFreeResidual': ['¬ (0 : Parity) = 1 (the closing absurdity, after 0 = 1 is obtained from the '
                                            'even cell and clause (d))'],
    'blankResidualOccurrence_lower_bound_thirteen': ['∀ m : Nat, m < 13 → 11 ≤ m → m % 2 = 1 → m = 11 (bounded, closed)'],
}
OPT_OWNERS = ['exists_lap_blankStage10', 'visitCount_blankStage10', 'exists_lap_blankStage11', 'visitCount_blankStage11']
OTHER_ROLE = {
    'show': 'definitional unfolding of the goal to the stated form (no `decide`)',
    'set_option': '`set_option maxRecDepth 4096 in` for the declaration that follows (the elaborator\'s evaluation of the '
                  'closure decide needs the depth: round C1 without it failed there with "maximum recursion depth")',
    'rfl': 'UNEXPECTED (no rfl is planned in the new modules)',
    'subst': 'substitution r := 11 from the hypothesis hr : r = 11',
}
OWN = ('the reviewed theorem (Stage5ResidualTarget.lean:68) destructures it as ⟨hK, _, _, hodd, _⟩ and uses only clause (d) '
       'and the second conjunct (.2.1) of StageAnchorFree, both at p\'s own cell')
T = 'Stage11ResidualTarget'
SITES = [
    (T, 'stage11_no_allOddCornerFreeResidual', r'^theorem stage11_no_allOddCornerFreeResidual :',
     'statement: ¬ AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p for every p (the type '
     'contains lapSymbols (lapIter 11 blank), unreduced, inside StageAnchorFree)'),
    (T, 'stage11_no_allOddCornerFreeResidual', r'^  intro p h$',
     'h : AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p introduced'),
    (T, 'stage11_no_allOddCornerFreeResidual', r'^  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h$',
     'h passed WHOLE to the reviewed allOddCornerFreeResidual_own_cell (no component of h projected here; ' + OWN + '); its '
     'result (parity (lapIter 11 blank p.cell) = 1, ¬ GammaCell (lapIter 11 blank) p.cell) is destructured; no lookahead '
     'term in the result type'),
    (T, 'stage11_no_allOddCornerFreeResidual', r'^  obtain ⟨_, _, _, hall, _⟩ := h$',
     'h DESTRUCTURED: the first component (StageAnchorFree ..., which holds the two lookahead conjuncts) bound as _, (b) _, '
     '(c) _, (d) as hall, (e) _; only hall is used'),
    (T, 'stage11_no_allOddCornerFreeResidual', r'^  exact absurd \(heven\.symm\.trans \(hall w s hconn\)\) \(by decide\)$',
     'hall (clause (d)) APPLIED at the even cell w of the component (hconn from stage11_component_has_even_cell): '
     'parity (lapIter 11 blank w) = 1, against heven'),
    (T, 'no_blankResidualOccurrence_eleven', r'^theorem no_blankResidualOccurrence_eleven :',
     'statement: ¬ BlankResidualOccurrence 11 p for every p'),
    (T, 'no_blankResidualOccurrence_eleven', r'^  intro p h$', 'h : BlankResidualOccurrence 11 p introduced'),
    (T, 'no_blankResidualOccurrence_eleven', r'^  obtain ⟨_, hres⟩ := h$',
     'h DESTRUCTURED: the first component (11 % 2 = 1) bound as _; the second, hres : AllOddCornerFreeResidual '
     '(lapIter 11 blank) (visitedIter 11 blank emptyVisited) p, kept whole'),
    (T, 'no_blankResidualOccurrence_eleven', r'^  exact stage11_no_allOddCornerFreeResidual p hres$',
     'hres passed WHOLE to stage11_no_allOddCornerFreeResidual'),
    (T, 'blankResidualOccurrence_lower_bound_thirteen', r'^theorem blankResidualOccurrence_lower_bound_thirteen :',
     'statement: BlankResidualOccurrence r p → 13 ≤ r (r a variable; lapIter r blank unreduced)'),
    (T, 'blankResidualOccurrence_lower_bound_thirteen', r'^  intro r p h$', 'h : BlankResidualOccurrence r p introduced'),
    (T, 'blankResidualOccurrence_lower_bound_thirteen', r'^  have h11 : 11 ≤ r := blankResidualOccurrence_lower_bound_eleven r p h$',
     'h passed WHOLE to the reviewed blankResidualOccurrence_lower_bound_eleven (11 ≤ r)'),
    (T, 'blankResidualOccurrence_lower_bound_thirteen',
     r'^  · have hr : r = 11 := \(by decide : .*\) r hlt h11 h\.1$',
     'h PROJECTED: h.1 : r % 2 = 1, the first component of BlankResidualOccurrence r p (the parity of r); the second '
     'component is not projected'),
    (T, 'blankResidualOccurrence_lower_bound_thirteen', r'^    exact absurd h \(no_blankResidualOccurrence_eleven p\)$',
     'h (now BlankResidualOccurrence 11 p, after subst r := 11) passed WHOLE to absurd against '
     'no_blankResidualOccurrence_eleven'),
]
HYP = {'stage11_no_allOddCornerFreeResidual': ['h', 'hall'], 'no_blankResidualOccurrence_eleven': ['h', 'hres'],
       'blankResidualOccurrence_lower_bound_thirteen': ['h']}
PRED = ['AllOddCornerFreeResidual', 'BlankResidualOccurrence', 'StageAnchorFree']
problems = []
lines_out = ['Evaluation-site listing of the m6-stage11-residual-components modules (by evaluation_sites.py, python3 -I;',
             'reads the placed modules TurmiteLean/Parity/BlankStage1011.lean and Stage11ResidualTarget.lean only).', '',
             'PART 1: every code line (outside comments and docstrings) containing decide, rfl, show, unfold, simp, set_option '
             'or subst.']
code_lines = {}
decl_of = {}
opt_seen = []
for m in MODS:
    src = open(f'{REPO}/TurmiteLean/Parity/{m}.lean', encoding='utf-8').read()
    lines = src.split('\n')
    clines = strip_comments(src).split('\n')
    code_lines[m] = (lines, clines)
    cur = None
    dec = {}
    pending = []
    for n, (l, cl) in enumerate(zip(lines, clines), 1):
        g = gen.match(l)
        if g:
            cur = g.group(1)
            for (pn, pl) in pending:
                lines_out.append(f'  {m}.lean:{pn} [{cur}] set_option: {OTHER_ROLE["set_option"]} | {pl}')
                opt_seen.append(cur)
            pending = []
        decl_of[(m, n)] = cur
        if re.match(r'^set_option ', cl):
            pending.append((n, cl.strip()))
            continue
        for tok in ('decide', 'rfl', 'show', 'unfold', 'simp', 'subst'):
            k = len(re.findall(r'\b' + tok + r'\b', cl))
            if not k:
                continue
            if tok in ('unfold', 'simp', 'rfl'):
                problems.append(f'{m}.lean:{n} contains {tok}')
            if tok == 'decide':
                dec.setdefault(cur, []).append((n, k, cl.strip()))
            else:
                lines_out.append(f'  {m}.lean:{n} [{cur}] {tok} ×{k}: {OTHER_ROLE.get(tok, "UNEXPECTED")} | {cl.strip()[:110]}')
    for d, occ in dec.items():
        total = sum(k for _, k, _ in occ)
        goals = GOALS.get(d, [])
        if total != len(goals):
            problems.append(f'{d}: {total} decide occurrences in the source, {len(goals)} goals listed')
        gi = 0
        for n, k, text in occ:
            for _ in range(k):
                g = goals[gi] if gi < len(goals) else 'UNLISTED'
                gi += 1
                lines_out.append(f'  {m}.lean:{n} [{d}] decide #{gi}: {g}')
    for d in GOALS:
        if d in dec or d not in [decl_of[k] for k in decl_of if k[0] == m]:
            continue
        problems.append(f'{d}: goals listed but no decide found')
if sorted(opt_seen) != sorted(OPT_OWNERS):
    problems.append(f'set_option owners {opt_seen} differ from the expected {OPT_OWNERS}')
counts = {}
for line in lines_out:
    mm = re.match(r'  (\w+)\.lean:\d+ \[[^\]]+\] (decide|rfl|show|set_option|subst)', line)
    if mm:
        counts[(mm.group(1), mm.group(2))] = counts.get((mm.group(1), mm.group(2)), 0) + 1
lines_out.append('  totals per module and token (each decide occurrence counted once; show/subst/set_option lines counted once '
                 'each): ' + ', '.join(f'{k[0]} {k[1]} {v}' for k, v in sorted(counts.items())))
lines_out += ['', 'PART 2: every code line where a hypothesis of type AllOddCornerFreeResidual, BlankResidualOccurrence or '
              'StageAnchorFree occurs (statement, introduction, destructuring, projection, application), with the components '
              'used.']
matched = set()
for m, d, pat, role in SITES:
    lines, clines = code_lines[m]
    hits = [n for n, cl in enumerate(clines, 1) if re.search(pat, cl) and decl_of.get((m, n)) == d]
    if len(hits) != 1:
        problems.append(f'site pattern {pat!r} in {d}: {len(hits)} matches')
        continue
    matched.add((m, hits[0]))
    lines_out.append(f'  {m}.lean:{hits[0]} [{d}] {role}')
    lines_out.append(f'      | {clines[hits[0] - 1].strip()[:150]}')
for m in MODS:
    lines, clines = code_lines[m]
    for n, cl in enumerate(clines, 1):
        d = decl_of.get((m, n))
        names = HYP.get(d, [])
        mention = any(re.search(r'(?<![\w.])' + re.escape(h) + r'(?![\w])', cl) for h in names)
        pmention = any(re.search(r'(?<![\w.])' + p + r'(?![\w])', cl) for p in PRED)
        if (mention or pmention) and (m, n) not in matched:
            problems.append(f'{m}.lean:{n} [{d}] mentions a listed hypothesis or predicate but is not in the table: {cl.strip()[:80]}')
proj = []
for m in MODS:
    lines, clines = code_lines[m]
    for n, cl in enumerate(clines, 1):
        for mm in re.finditer(r'\)\.(\d)(\.\d)?|\b(h\w*)\.(\d)(\.\d)?', cl):
            proj.append((m, n, mm.group(0)))
        if '.2.2' in cl:
            problems.append(f'{m}.lean:{n} contains a .2.2 projection')
lines_out += ['', 'Numeric projections in the code of the new modules (.1, .2, .2.1, ...): ' +
              (', '.join(f'{m}.lean:{n} {t}' for m, n, t in proj) if proj else 'none')]
lines_out += ['', 'The predicate names AllOddCornerFreeResidual / BlankResidualOccurrence / StageAnchorFree in the CODE of '
              'BlankStage1011.lean (expected none): ' +
              str([n for n, cl in enumerate(code_lines['BlankStage1011'][1], 1)
                   if any(re.search(r'\b' + p + r'\b', cl) for p in PRED)])]
lines_out += ['', 'PROBLEMS: ' + ('none' if not problems else '; '.join(problems)),
              'EVALUATION SITES ' + ('PASS' if not problems else 'FAIL')]
open(out, 'w', encoding='utf-8').write('\n'.join(lines_out) + '\n')
print('\n'.join(lines_out))
sys.exit(0 if not problems else 1)
