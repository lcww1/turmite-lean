"""Evaluation-site listing (step 5 of the brief) of the m6-stage7-residual-components milestone. Reads the two placed
modules only (no Lean is run, nothing is evaluated); writes the listing to the path given; exit 0 iff every check holds.
Adapted by this milestone's agent from the m6-stage5-residual-components agent's evaluation_sites.py.

Part 1: every line of the new modules containing `decide`, `rfl`, `show`, `unfold`, `simp`, `set_option` (and, beyond
the brief's list, `subst`) outside comments and docstrings, with its module, line number and the declaration it belongs
to, and the goal or role of each occurrence. The goals were read from the proof source by the agent and are written in
the table GOALS below; the script checks that every declaration has exactly as many listed goals as its source has
`decide` occurrences, and lists the other tokens.
Part 2: every line where a hypothesis of type `AllOddCornerFreeResidual …`, `BlankResidualOccurrence …` or
`StageAnchorFree …` occurs — a statement whose type contains it, or a hypothesis introduced, destructured or applied — with
exactly which components are used there. The table SITES below names, per declaration, the hypothesis names and the line
patterns; the script checks that each pattern matches exactly one code line of its declaration and that EVERY code line of
the new modules that mentions one of those hypothesis names (as a whole word) or one of the three predicate names is in the
table. Projections: it also lists every `.1`, `.2`, `.2.1`, `.2.2` projection in the code and fails on a `.2.2`.
Usage: python3 -I evaluation_sites.py <out file>"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['BlankStage67', 'Stage7ResidualTarget']
out = sys.argv[1]
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
GOALS = {
    'lapSymbols_blankStage5': ['∀ y, y ∈ blankCore → ¬ y ∈ blankRing (the core and the ring are disjoint)',
                               '(2 : Symbol) + increment 2 = 0 (a core cell)', '(1 : Symbol) + increment 1 = 2 (a ring cell)',
                               '(0 : Symbol) + increment 0 = 0 (any other cell)'],
    'itinerary_blankStage6_trace': ['the whole statement: indices 0-4 of the frozen itinerary of blankStage6 equal '
                                    'blankCoreTrace ++ [axisEdge]'],
    'exists_lap_blankStage6': ['0 < 4', 'itinerary blankStage6 4 = axisEdge (closure)',
                               '∀ m, m < 4 → 0 < m → itinerary blankStage6 m ≠ axisEdge (first return)'],
    'visitCount_blankStage6': ['0 < 4', 'itinerary blankStage6 4 = axisEdge', '∀ m, m < 4 → 0 < m → itinerary blankStage6 m ≠ axisEdge',
                               '(List.range 4).map (fun k => (itinerary blankStage6 k).cell) = blankCoreTrace.map HalfEdge.cell',
                               '∀ y, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1',
                               '∀ y, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore'],
    'lapSymbols_blankStage6': ['∀ y, y ∈ blankCore → ¬ y ∈ blankRing (the core and the ring are disjoint)',
                               '(0 : Symbol) + increment 1 = 1 (a core cell)', '(2 : Symbol) + increment 0 = 2 (a ring cell)',
                               '(0 : Symbol) + increment 0 = 0 (any other cell)'],
    'itinerary_blankStage7_trace': ['the whole statement: indices 0-4 of the frozen itinerary of blankStage7 equal '
                                    'blankCoreTrace ++ [axisEdge]'],
    'exists_lap_blankStage7': ['0 < 4', 'itinerary blankStage7 4 = axisEdge (closure)',
                               '∀ m, m < 4 → 0 < m → itinerary blankStage7 m ≠ axisEdge (first return)'],
    'visitCount_blankStage7': ['0 < 4', 'itinerary blankStage7 4 = axisEdge', '∀ m, m < 4 → 0 < m → itinerary blankStage7 m ≠ axisEdge',
                               '(List.range 4).map (fun k => (itinerary blankStage7 k).cell) = blankCoreTrace.map HalfEdge.cell',
                               '∀ y, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1',
                               '∀ y, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore'],
    'visitedIter_six_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 5 blank) x)` of the definition of '
                              'lapVisited, written out in the `show`'],
    'visitedIter_seven_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 6 blank) x)` of the definition of '
                                'lapVisited, written out in the `show`'],
    'stage7_odd_iff': ['parity 1 = 1 (a core cell)', '¬ parity 2 = 1 (a ring cell)', '¬ parity 0 = 1 (any other cell)'],
    'blankResidualOccurrence_lower_bound_nine': ['∀ m : Nat, m < 9 → 7 ≤ m → m % 2 = 1 → m = 7 (bounded, closed)'],
}
OTHER_ROLE = {
    'show': 'definitional unfolding of the goal to the stated form (no evaluation)',
    'set_option': 'UNEXPECTED (no set_option is planned in the new modules)',
    'rfl': 'UNEXPECTED (no rfl is planned in the new modules)',
    'subst': 'substitution r := 7 from the hypothesis hr : r = 7 (no evaluation)',
}
# Part 2 table: (module, declaration, line regex, role)
SITES = [
    ('Stage7ResidualTarget', 'stage7_no_allOddCornerFreeResidual', r'^theorem stage7_no_allOddCornerFreeResidual :',
     'statement: ¬ AllOddCornerFreeResidual (lapIter 7 blank) (visitedIter 7 blank emptyVisited) p for every p '
     '(the type contains lapSymbols (lapIter 7 blank), unreduced, inside StageAnchorFree)'),
    ('Stage7ResidualTarget', 'stage7_no_allOddCornerFreeResidual', r'^  intro p h$',
     'h : AllOddCornerFreeResidual (lapIter 7 blank) (visitedIter 7 blank emptyVisited) p introduced'),
    ('Stage7ResidualTarget', 'stage7_no_allOddCornerFreeResidual',
     r'^  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h$',
     'h passed WHOLE to the reviewed allOddCornerFreeResidual_own_cell (no component of h projected here); its result '
     '(parity (lapIter 7 blank p.cell) = 1, ¬ GammaCell (lapIter 7 blank) p.cell) is destructured; no lookahead term in '
     'the result type'),
    ('Stage7ResidualTarget', 'no_blankResidualOccurrence_seven', r'^theorem no_blankResidualOccurrence_seven :',
     'statement: ¬ BlankResidualOccurrence 7 p for every p'),
    ('Stage7ResidualTarget', 'no_blankResidualOccurrence_seven', r'^  intro p h$',
     'h : BlankResidualOccurrence 7 p introduced'),
    ('Stage7ResidualTarget', 'no_blankResidualOccurrence_seven', r'^  obtain ⟨_, hres⟩ := h$',
     'h DESTRUCTURED: the first component (7 % 2 = 1) bound as _; the second, hres : AllOddCornerFreeResidual '
     '(lapIter 7 blank) (visitedIter 7 blank emptyVisited) p, kept whole'),
    ('Stage7ResidualTarget', 'no_blankResidualOccurrence_seven', r'^  exact stage7_no_allOddCornerFreeResidual p hres$',
     'hres passed WHOLE to stage7_no_allOddCornerFreeResidual'),
    ('Stage7ResidualTarget', 'blankResidualOccurrence_lower_bound_nine', r'^theorem blankResidualOccurrence_lower_bound_nine :',
     'statement: BlankResidualOccurrence r p → 9 ≤ r (r a variable; lapIter r blank unreduced)'),
    ('Stage7ResidualTarget', 'blankResidualOccurrence_lower_bound_nine', r'^  intro r p h$',
     'h : BlankResidualOccurrence r p introduced'),
    ('Stage7ResidualTarget', 'blankResidualOccurrence_lower_bound_nine',
     r'^  have h7 : 7 ≤ r := blankResidualOccurrence_lower_bound r p h$',
     'h passed WHOLE to the reviewed blankResidualOccurrence_lower_bound (7 ≤ r)'),
    ('Stage7ResidualTarget', 'blankResidualOccurrence_lower_bound_nine', r'^      obtain ⟨h1, _⟩ := h$',
     'h DESTRUCTURED inside `have hodd`: the first component h1 : r % 2 = 1 used; the second bound as _'),
    ('Stage7ResidualTarget', 'blankResidualOccurrence_lower_bound_nine',
     r'^    exact absurd h \(no_blankResidualOccurrence_seven p\)$',
     'h (now BlankResidualOccurrence 7 p, after subst r := 7) passed WHOLE to absurd against no_blankResidualOccurrence_seven'),
]
HYP = {'stage7_no_allOddCornerFreeResidual': ['h'], 'no_blankResidualOccurrence_seven': ['h', 'hres'],
       'blankResidualOccurrence_lower_bound_nine': ['h']}
PRED = ['AllOddCornerFreeResidual', 'BlankResidualOccurrence', 'StageAnchorFree']
problems = []
lines_out = ['Evaluation-site listing of the m6-stage7-residual-components modules (by evaluation_sites.py, python3 -I;',
             'reads the placed modules TurmiteLean/Parity/BlankStage67.lean and Stage7ResidualTarget.lean only).', '',
             'PART 1: every code line (outside comments and docstrings) containing decide, rfl, show, unfold, simp, set_option '
             'or subst.']
code_lines = {}
decl_of = {}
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
                problems.append(f'{m}.lean:{pn} set_option (none planned)')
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
        if d in [x for x in dec] or d not in [decl_of[k] for k in decl_of if k[0] == m]:
            continue
        problems.append(f'{d}: goals listed but no decide found')
counts = {}
for line in lines_out:
    mm = re.match(r'  (\w+)\.lean:\d+ \[[^\]]+\] (decide|rfl|show|set_option|subst)', line)
    if mm:
        counts[(mm.group(1), mm.group(2))] = counts.get((mm.group(1), mm.group(2)), 0) + 1
lines_out.append('  totals per module and token (each decide occurrence counted once; show/subst lines counted once each): ' +
                 ', '.join(f'{k[0]} {k[1]} {v}' for k, v in sorted(counts.items())))
lines_out += ['', 'PART 2: every code line where a hypothesis of type AllOddCornerFreeResidual, BlankResidualOccurrence or '
              'StageAnchorFree occurs (statement, introduction, destructuring, application), with the components used.']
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
        for mm in re.finditer(r'\)\.(\d)(\.\d)?|\b(h\w*)\.(\d)', cl):
            proj.append((m, n, mm.group(0)))
        if '.2.2' in cl:
            problems.append(f'{m}.lean:{n} contains a .2.2 projection')
lines_out += ['', 'Projections in the code of the new modules (.1, .2, .2.1, ...): ' +
              (', '.join(f'{m}.lean:{n} {t}' for m, n, t in proj) if proj else 'none')]
lines_out += ['', 'The predicate names AllOddCornerFreeResidual / BlankResidualOccurrence / StageAnchorFree in the CODE of '
              'BlankStage67.lean: ' + str([n for n, cl in enumerate(code_lines['BlankStage67'][1], 1)
                                           if any(re.search(r'\b' + p + r'\b', cl) for p in PRED)])]
lines_out += ['', 'PROBLEMS: ' + ('none' if not problems else '; '.join(problems)),
              'EVALUATION SITES ' + ('PASS' if not problems else 'FAIL')]
open(out, 'w', encoding='utf-8').write('\n'.join(lines_out) + '\n')
print('\n'.join(lines_out))
sys.exit(0 if not problems else 1)
