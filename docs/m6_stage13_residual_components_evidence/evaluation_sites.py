"""Evaluation-site listing (step 5 of the brief) of the m6-stage13-residual-components milestone. Reads the three placed
modules only (printed; no Lean is run, nothing about cells or curves is computed); writes the listing to the path given;
exit 0 iff every check holds. Adapted by this milestone's agent from the m6-stage11-residual-components agent's
evaluation_sites.py (scratchpad/s11res/).

Part 1: every code line (outside comments and docstrings) of the new modules containing `decide`, `rfl`, `show`,
`unfold`, `simp`, `set_option` or `subst`, with its module, line number and declaration, and the goal or role of each
occurrence. The goals were read from the proof source by the agent and are written in the table GOALS; the script checks
that every declaration has exactly as many listed goals as its source has `decide` occurrences (a whole-word `decide`;
the reviewed names decide_eq_true_iff / decide_eq_true / decide_eq_false / of_decide_eq_true are not occurrences).
Part 2: every code line where a hypothesis or goal of type `AllOddCornerFreeResidual ...`, `BlankResidualOccurrence ...`
or `StageAnchorFree ...` occurs -- a statement whose type contains it, a hypothesis introduced, destructured, projected or
applied, a goal split -- with exactly which components are used there. Each pattern of the table SITES must match exactly
one code line of its declaration, and EVERY code line that mentions one of the listed hypothesis names of its declaration
(whole word) or one of the three predicate names must be in the table. Numeric projections are listed; a `.2.2` in
Stage13ResidualTarget.lean is a problem.
Part 3: every code line that applies `lapSymbols` or `lapVisited`, unfolds `lapSymbols` in a `show`, or names
`Exchanged`, `exchanged_iff`, `AttachedAt`, `OnCompanion` or `CompanionCell`, with the field it concerns. Each pattern of
the table APPL must match exactly one code line of its declaration, and every code line containing one of those words
must be in the table.
Usage: python3 -I evaluation_sites.py <out file>"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead']
out = sys.argv[1]
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def lap_facts(f):
    return ['0 < 4', 'itinerary %s 4 = axisEdge (closure)' % f,
            '∀ m, m < 4 → 0 < m → itinerary %s m ≠ axisEdge (first return)' % f]
def count_facts(f, tr, lst):
    return lap_facts(f) + ['(List.range 4).map (fun k => (itinerary %s k).cell) = %s.map HalfEdge.cell (the cell list of '
                           'one period)' % (f, tr),
                           '∀ y, y ∈ %s → (%s.map HalfEdge.cell).count y = 1 (closed over the list)' % (lst, tr),
                           '∀ y, y ∈ %s.map HalfEdge.cell → y ∈ %s (closed inclusion)' % (tr, lst)]
TR11 = 'blankStage11Trace.map HalfEdge.cell'
LOOP = 'loopHalfEdges (0, 2)'
GOALS = {
    'lapSymbols_blankStage11': ['∀ y, y ∈ %s → blankStage11 y + increment ((%s).count y) = blankStage12 y (closed over the '
                                'cell list of the reviewed stage-11 period)' % (TR11, TR11),
                                '∀ y, y ∈ blankThree11 → y ∈ %s (closed inclusion)' % TR11,
                                '∀ y, y ∈ blankTwo11 → y ∈ %s (closed inclusion)' % TR11,
                                '∀ y, y ∈ blankTwo12 → y ∈ %s (closed inclusion)' % TR11,
                                '∀ y, y ∈ blankOne11 → y ∈ %s ∨ y ∈ blankOne12 (closed)' % TR11,
                                '(1 : Symbol) + increment 0 = 1 (a cell of blankOne11 off the period)',
                                '∀ y, y ∈ blankOne12 → y ∈ %s ∨ y ∈ blankOne11 (closed)' % TR11,
                                '(0 : Symbol) + increment 0 = 0 (any other cell off the period)'],
    'itinerary_blankStage12_trace': ['the whole statement: indices 0-4 of the frozen itinerary of blankStage12 equal '
                                     'blankCoreTrace ++ [axisEdge]'],
    'exists_lap_blankStage12': lap_facts('blankStage12'),
    'visitCount_blankStage12': count_facts('blankStage12', 'blankCoreTrace', 'blankCore'),
    'lapSymbols_blankStage12': ['∀ y, y ∈ blankTwo12 → y ∉ blankCore (closed)', '∀ y, y ∈ blankOne12 → y ∉ blankCore (closed)',
                                '(0 : Symbol) + increment 1 = 1 (a core cell)'],
    'itinerary_blankStage13_trace': ['the whole statement: indices 0-4 of the FROZEN itinerary of blankStage13 equal '
                                     'blankCoreTrace ++ [axisEdge]'],
    'exists_lap_blankStage13': lap_facts('blankStage13'),
    'visitCount_blankStage13': count_facts('blankStage13', 'blankCoreTrace', 'blankCore'),
    'visitedIter_twelve_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 11 blank) x)` of the definition '
                                 'of lapVisited, written out in the `show`',
                                 '∀ y, y ∈ %s → y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell '
                                 '(closed over the list)' % TR11],
    'visitedIter_thirteen_blank': ['not a tactic: the Bool `decide (0 < visitCount (lapIter 12 blank) x)` of the definition '
                                   'of lapVisited, written out in the `show`'],
    'stage13_odd_iff': ['parity 1 = 1 (a core cell)', '∀ y, y ∈ blankTwo12 → y ∉ blankOne12 (closed)',
                        '¬ parity 2 = 1 (a cell of blankTwo12)', 'parity 1 = 1 (a cell of blankOne12)',
                        '¬ parity 0 = 1 (any other cell)'],
    'stage13_odd_off_iff': ['∀ y, y ∈ blankOne12 → ¬ y ∈ blankCore (closed)'],
    'isCornerCell_stage13_iff': ['not a tactic: the Bool `decide (y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map '
                                 'HalfEdge.cell)` in the statement of the local hV',
                                 'not a tactic: the same Bool written out in the `show` of hV',
                                 'the closed corner table: ∀ x, x ∈ blankLap10Trace.map HalfEdge.cell → (the pairs condition '
                                 'of isCornerCell_iff_pairs for the Boolean V13 at x ↔ x ∈ stage13Corners) (after revert)',
                                 '∀ y, y ∈ blankCore → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)',
                                 '∀ y, y ∈ blankRing → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)',
                                 '∀ y, y ∈ stage13Corners → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)'],
    'stage13_candidate_component': ['the two orbit lists of length 4 (of stage13Candidate and of cross stage13Candidate, in '
                                    'the frozen stage-13 tiling) concatenated equal %s' % LOOP,
                                    '0 < 4 (positive period, orbit of the candidate)',
                                    '(tiling blankStage13).curveGraph.power 4 stage13Candidate = stage13Candidate (period)',
                                    '0 < 4 (positive period, orbit of the crossing partner)',
                                    '(tiling blankStage13).curveGraph.power 4 (cross stage13Candidate) = cross stage13Candidate '
                                    '(period)'],
    'stage13_candidate_visited': ['∀ r, r ∈ %s → r.cell ∈ blankCore ∨ r.cell ∈ blankRing ∨ r.cell ∈ blankLap10Trace.map '
                                  'HalfEdge.cell (closed)' % LOOP],
    'stage13_candidate_off_gamma': ['∀ r, r ∈ %s → r.cell ∉ blankCore (closed)' % LOOP],
    'stage13_candidate_not_meetsLine': ['∀ r, r ∈ %s → (midpoint r).2 ≠ -1 (closed)' % LOOP],
    'stage13_candidate_above': ['∀ r, r ∈ %s → 0 ≤ r.cell.2 (closed)' % LOOP],
    'stage13_candidate_odd': ['∀ r, r ∈ %s → r.cell ∈ blankOne12 (closed)' % LOOP],
    'stage13_candidate_no_corner': ['∀ r, r ∈ %s → r.cell ∉ stage13Corners (closed)' % LOOP],
    'stage13_candidate_cases': ['∀ y, y ∈ blankOne12 → ⟨y, Side.%s⟩ ∈ %s ∨ y.2 < 0 ∨ ∃ q, q ∈ stage13Nearby ⟨y, Side.%s⟩ ∧ '
                                '(parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) (closed '
                                'over the list; the frozen stage-13 tiling at explicit half-edges)' % (s, LOOP, s)
                                for s in ('north', 'east', 'south', 'west')],
    'stage13_residual_only_on_candidate_loop': ['¬ (0 : Parity) = 1 (the closing absurdity, after 0 = 1 is obtained from '
                                                'an even nearby cell and clause (d))'],
    'lapSymbols_blankStage13': ['(1 : Symbol) + increment 1 = 2 (a core cell)'],
    'itinerary_blankStage14_trace': ['the whole statement: indices 0-4 of the FROZEN itinerary of blankStage14 equal '
                                     'blankEastTrace ++ [axisEdge]'],
    'exists_lap_blankStage14': lap_facts('blankStage14'),
    'visitCount_blankStage14': count_facts('blankStage14', 'blankEastTrace', 'blankEast'),
    'stage14_no_attachment': ['¬ (0 : Nat) = 1 (a cell off blankEast has count 0, not 1)',
                              '∀ y, y ∈ blankEast → parity (blankStage14 y) ≠ 1 (closed: the stage-14 symbol 2 on blankEast)',
                              '¬ (1 : Nat) = 2 (the count-2 alternative of exchanged_iff)'],
    'stage13_candidate_off_next_gamma': ['∀ r, r ∈ %s → r.cell ∉ blankEast (closed)' % LOOP],
    'blankResidualOccurrence_thirteen': ['13 % 2 = 1'],
    'blankResidualOccurrence_thirteen_iff': ['13 % 2 = 1'],
}
OTHER_ROLE = {
    'show': 'definitional unfolding of the goal to the stated form (no `decide`)',
    'set_option': 'UNEXPECTED (no set_option is planned)', 'rfl': 'UNEXPECTED (no rfl is planned)',
    'subst': 'UNEXPECTED (no subst is planned)',
}
R, L, B = 'Stage13ResidualTarget', 'Stage13Lookahead', 'BlankStage1213'
LOOK = ('its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols '
        'of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt')
SITES = [
    (R, 'allOddCornerFreeResidual_of_connected', r'^theorem allOddCornerFreeResidual_of_connected :',
     'statement: AllOddCornerFreeResidual σ V p → AllOddCornerFreeResidual σ V q for any σ, V (σ a variable; ' + LOOK + ')'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^  intro σ V p q hpq h$', 'h : AllOddCornerFreeResidual σ V p introduced'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^  obtain ⟨hK, hL, hA, hO, hC⟩ := h$',
     'h DESTRUCTURED into its five clauses: hK (StageAnchorFree σ V p, ' + LOOK + '), hL (b), hA (c), hO (d), hC (e)'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^  refine ⟨\?_, \?_, \?_, \?_, \?_⟩$',
     'the GOAL AllOddCornerFreeResidual σ V q split into its five clauses'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^    exact hK w s \(\(tiling σ\)\.curveGraph\.connected_trans hpq hw\)$',
     'hK APPLIED at a cell w of the component of q (connected to p); its whole four-conjunct value is returned for the same '
     'cell (no conjunct is projected)'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^    exact hL \(\(meetsLine_iff_of_connected \(tiling σ\) hpq\)\.mpr hm\)$',
     'hL (clause (b)) applied, through the reviewed meetsLine_iff_of_connected'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^    exact hA r ', 'hA (clause (c)) applied at a half-edge r'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^    exact hO w s ', 'hO (clause (d)) applied at a cell w'),
    (R, 'allOddCornerFreeResidual_of_connected', r'^    exact hC w s ', 'hC (clause (e)) applied at a cell w'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^theorem stage13_residual_only_on_candidate_loop :',
     'statement: AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) p → p ∈ ' + LOOP + ' (' +
     LOOK + ')'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^  intro p h$', 'h : AllOddCornerFreeResidual σ₁₃ V₁₃ p introduced'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h$',
     'h passed WHOLE to the reviewed allOddCornerFreeResidual_own_cell (Stage5ResidualTarget.lean:68; it uses clause (d) '
     'and the second conjunct of StageAnchorFree at p\'s own cell); its result has no lookahead term'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^  obtain ⟨hK, _, hA, hO, hC⟩ := h$',
     'h DESTRUCTURED: hK (StageAnchorFree, ' + LOOK + '), clause (b) bound as _, hA (c), hO (d), hC (e)'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^  · exact absurd \(hA p \(\.refl _\)\) \(Int\.not_le\.mpr hb\)$',
     'hA (clause (c)) applied at p itself'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^    · exact absurd \(h0\.symm\.trans \(hO q\.cell q\.side hpq\)\) \(by decide\)$',
     'hO (clause (d)) applied at the nearby half-edge q'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^    · exact absurd h1 \(hK q\.cell q\.side hpq\)\.2\.1$',
     'hK APPLIED at the nearby half-edge q and PROJECTED by .2.1: only the second conjunct (¬ GammaCell σ₁₃ at q\'s cell) is '
     'used; the type of hK q.cell q.side hpq holds the lookahead conjuncts; no .2.2 (the elaborator\'s reduction list '
     'for this theorem holds StageAnchorFree ↦ 4 and GammaCell ↦ 1 and no lapSymbols, CompanionCell or OnCompanion: '
     'elaboration_diagnostics.txt)'),
    (R, 'stage13_residual_only_on_candidate_loop', r'^    · exact absurd h2 \(hC q\.cell q\.side hpq\)$',
     'hC (clause (e)) applied at the nearby half-edge q'),
    (L, 'stage13_candidate_stageAnchorFree', r'^theorem stage13_candidate_stageAnchorFree :',
     'statement: StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate (the type names the '
     'lookahead conjuncts; the elaborator\'s lists for this theorem hold StageAnchorFree and no lapSymbols: '
     'elaboration_diagnostics.txt)'),
    (L, 'stage13_candidate_stageAnchorFree', r'^  intro w s h$',
     'the GOAL StageAnchorFree ... unfolded by intro to its binders (w, s, h : the CurveConnected hypothesis)'),
    (L, 'stage13_candidate_stageAnchorFree', r'^  exact ⟨stage13_candidate_visited w s h',
     'the four conjuncts constructed at the cell w: [S18], [S19] (stage 13), [S37], [S38] (the lookahead conjuncts)'),
    (L, 'stage13_candidate_residual', r'^theorem stage13_candidate_residual :',
     'statement: AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate'),
    (L, 'stage13_candidate_residual', r'^  ⟨stage13_candidate_stageAnchorFree, ',
     'the five clauses constructed: [S39], [S20], [S21], [S22], [S23]'),
    (L, 'blankResidualOccurrence_thirteen', r'^theorem blankResidualOccurrence_thirteen :',
     'statement: BlankResidualOccurrence 13 stage13Candidate'),
    (L, 'blankResidualOccurrence_thirteen', r'^  ⟨by decide, stage13_candidate_residual⟩$',
     'the two components constructed: 13 % 2 = 1 by decide, [S40]'),
    (L, 'exists_blankResidualOccurrence_thirteen', r'^theorem exists_blankResidualOccurrence_thirteen :',
     'statement: ∃ p, BlankResidualOccurrence 13 p'),
    (L, 'exists_blankResidualOccurrence_thirteen', r'^  ⟨stage13Candidate, blankResidualOccurrence_thirteen⟩$',
     'the witness and [S41]'),
    (L, 'blankResidualOccurrence_thirteen_iff', r'^theorem blankResidualOccurrence_thirteen_iff :',
     'statement: BlankResidualOccurrence 13 p ↔ p ∈ ' + LOOP + ' for every p'),
    (L, 'blankResidualOccurrence_thirteen_iff', r'^  · intro h$', 'h : BlankResidualOccurrence 13 p introduced'),
    (L, 'blankResidualOccurrence_thirteen_iff', r'^    exact stage13_residual_only_on_candidate_loop p h\.2$',
     'h PROJECTED: h.2, the AllOddCornerFreeResidual component, passed WHOLE to [S28]; h.1 (13 % 2 = 1) not used'),
    (L, 'blankResidualOccurrence_thirteen_iff', r'^    exact ⟨by decide, allOddCornerFreeResidual_of_connected',
     'the GOAL BlankResidualOccurrence 13 p constructed: 13 % 2 = 1 by decide and [S25] transporting [S40] along [S17]'),
    (L, 'blankResidualOccurrence_first_at_thirteen', r'^theorem blankResidualOccurrence_first_at_thirteen :',
     'statement: (∃ p, BlankResidualOccurrence 13 p) ∧ ∀ r p, BlankResidualOccurrence r p → 13 ≤ r'),
    (L, 'blankResidualOccurrence_first_at_thirteen', r'^  ⟨exists_blankResidualOccurrence_thirteen, blankResidualOccurrence_lower_bound_thirteen⟩$',
     'the pair [S42] and the reviewed blankResidualOccurrence_lower_bound_thirteen (Stage11ResidualTarget.lean:156)'),
]
HYP = {'allOddCornerFreeResidual_of_connected': ['h', 'hK', 'hL', 'hA', 'hO', 'hC'],
       'stage13_residual_only_on_candidate_loop': ['h', 'hK', 'hA', 'hO', 'hC'],
       'blankResidualOccurrence_thirteen_iff': ['h']}
PRED = ['AllOddCornerFreeResidual', 'BlankResidualOccurrence', 'StageAnchorFree']
APPL = [
    (B, 'lapSymbols_blankStage11', r'^theorem lapSymbols_blankStage11 :', 'statement: lapSymbols blankStage11 = blankStage12 '
     '(lap 11, the stage-11 field)'),
    (B, 'lapSymbols_blankStage11', r'^  show blankStage11 x \+ increment \(visitCount blankStage11 x\) = blankStage12 x$',
     'lapSymbols of the STAGE-11 field unfolded at x by `show`'),
    (B, 'lapIter_twelve_blank', r'congrArg lapSymbols lapIter_eleven_blank', 'congrArg lapSymbols of lapIter 11 blank = '
     'blankStage11 (stage 11)'),
    (B, 'lapSymbols_blankStage12', r'^theorem lapSymbols_blankStage12 :', 'statement: lapSymbols blankStage12 = blankStage13 '
     '(lap 12, the stage-12 field)'),
    (B, 'lapSymbols_blankStage12', r'^  show blankStage12 x \+ increment \(visitCount blankStage12 x\) = blankStage13 x$',
     'lapSymbols of the STAGE-12 field unfolded at x by `show`'),
    (B, 'lapIter_thirteen_blank', r'congrArg lapSymbols lapIter_twelve_blank', 'congrArg lapSymbols of lapIter 12 blank = '
     'blankStage12 (stage 12)'),
    (B, 'visitedIter_twelve_blank', r'lapVisited \(lapIter 11 blank\)', 'lapVisited of the STAGE-11 field (the reviewed '
     'visitedIter_succ\' 11)'),
    (B, 'visitedIter_thirteen_blank', r'lapVisited \(lapIter 12 blank\)', 'lapVisited of the STAGE-12 field (the reviewed '
     'visitedIter_succ\' 12)'),
    (L, 'lapSymbols_blankStage13', r'^theorem lapSymbols_blankStage13 :', 'statement: lapSymbols blankStage13 = blankStage14 '
     '(lap 13, the stage-13 field; after the gate)'),
    (L, 'lapSymbols_blankStage13', r'^  show blankStage13 x \+ increment \(visitCount blankStage13 x\) = blankStage14 x$',
     'lapSymbols of the STAGE-13 field unfolded at x by `show`'),
    (L, 'lapIter_fourteen_blank', r'congrArg lapSymbols lapIter_thirteen_blank', 'congrArg lapSymbols of lapIter 13 blank = '
     'blankStage13 (stage 13)'),
    (L, 'stage14_no_attachment', r'^theorem stage14_no_attachment :', 'statement: ¬ AttachedAt (lapIter 14 blank) x u for '
     'every x, u (the stage-14 field; the definition of AttachedAt names Exchanged)'),
    (L, 'stage14_no_attachment', r'^  rw \[lapIter_fourteen_blank\] at h$', 'h : AttachedAt (lapIter 14 blank) x u rewritten '
     'to AttachedAt blankStage14 x u'),
    (L, 'stage14_no_attachment', r'^  obtain ⟨hv, hex, _⟩ := h$', 'AttachedAt blankStage14 x u DESTRUCTURED: hv (visit '
     'count 1), hex : Exchanged blankStage14 x, the third conjunct (¬ OnGamma) bound as _; no tactic of the proof is '
     '`unfold`, but the elaborator\'s reduction list for this theorem holds Exchanged ↦ 2 (elaboration_diagnostics.txt)'),
    (L, 'stage14_no_attachment', r'^  rcases \(exchanged_iff blankStage14 x\)\.mp hex with ⟨_, hp⟩ \| h2$',
     'the exchange-site predicate of the STAGE-14 field at x (x ∈ blankEast, from hv) decided through the reviewed '
     'criterion exchanged_iff (Lap.lean:153): (count 1 and odd stage-14 symbol) or count 2. No text of the module forms '
     'the symbol after lap 14; in elaborating this theorem Lean unfolds the definition Exchanged (Exchanged ↦ 2), whose '
     'body (Lap.lean:92) names rotorOf (lapSymbols blankStage14 x) at the variable cell x; its lists for this theorem '
     'hold no lapSymbols, increment, visitCount or rotorOf, and the kernel\'s list holds no Exchanged '
     '(elaboration_diagnostics.txt)'),
    (L, 'stage14_no_companionCell', r'^theorem stage14_no_companionCell :', 'statement: ¬ CompanionCell (lapIter 14 blank) w '
     'for every w (the stage-14 field)'),
    (L, 'stage14_no_companionCell', r'^  obtain ⟨_, x, u, ha, _⟩ := h$', 'CompanionCell (lapIter 14 blank) w DESTRUCTURED to '
     'OnCompanion and its AttachedAt (lapIter 14 blank) x u (ha); the side and the connection bound as _'),
    (L, 'stage13_candidate_off_next_gamma', r'^theorem stage13_candidate_off_next_gamma :', 'statement: ¬ GammaCell '
     '(lapSymbols (lapIter 13 blank)) w on the candidate component (the field after lap 13)'),
    (L, 'stage13_candidate_off_next_gamma', r'^  have h14 : lapSymbols \(lapIter 13 blank\) = lapIter 14 blank',
     'lapSymbols (lapIter 13 blank) identified with lapIter 14 blank by the reviewed lapIter_succ\' 13'),
    (L, 'stage13_candidate_no_next_companion', r'^theorem stage13_candidate_no_next_companion :', 'statement: ¬ CompanionCell '
     '(lapSymbols (lapIter 13 blank)) w on the candidate component (the field after lap 13)'),
    (L, 'stage13_candidate_no_next_companion', r'^  have h14 : lapSymbols \(lapIter 13 blank\) = lapIter 14 blank',
     'lapSymbols (lapIter 13 blank) identified with lapIter 14 blank by the reviewed lapIter_succ\' 13'),
]
WORDS3 = ['lapSymbols', 'lapVisited', 'Exchanged', 'exchanged_iff', 'AttachedAt', 'OnCompanion', 'CompanionCell']
problems = []
opened = []
lines_out = ['Evaluation-site listing of the m6-stage13-residual-components modules (by evaluation_sites.py, python3 -I;',
             'reads the placed modules TurmiteLean/Parity/BlankStage1213.lean, Stage13ResidualTarget.lean and',
             'Stage13Lookahead.lean only).', '',
             'PART 1: every code line (outside comments and docstrings) containing decide, rfl, show, unfold, simp, set_option '
             'or subst.']
code_lines, decl_of = {}, {}
for m in MODS:
    p = f'{REPO}/TurmiteLean/Parity/{m}.lean'
    opened.append(p)
    src = open(p, encoding='utf-8').read()
    lines = src.split('\n')
    clines = strip_comments(src).split('\n')
    code_lines[m] = (lines, clines)
    cur = None
    dec = {}
    for n, (l, cl) in enumerate(zip(lines, clines), 1):
        g = gen.match(l)
        if g:
            cur = g.group(1)
        decl_of[(m, n)] = cur
        for tok in ('decide', 'rfl', 'show', 'unfold', 'simp', 'subst', 'set_option'):
            k = len(re.findall(r'\b' + tok + r'\b', cl))
            if not k:
                continue
            if tok in ('unfold', 'simp', 'rfl', 'subst', 'set_option'):
                problems.append(f'{m}.lean:{n} contains {tok}')
            if tok == 'decide':
                dec.setdefault(cur, []).append((n, k))
            else:
                lines_out.append(f'  {m}.lean:{n} [{cur}] {tok} ×{k}: {OTHER_ROLE.get(tok, "UNEXPECTED")} | {cl.strip()[:110]}')
    for d, occ in dec.items():
        total = sum(k for _, k in occ)
        goals = GOALS.get(d, [])
        if total != len(goals):
            problems.append(f'{d}: {total} decide occurrences in the source, {len(goals)} goals listed')
        gi = 0
        for n, k in occ:
            for _ in range(k):
                g = goals[gi] if gi < len(goals) else 'UNLISTED'
                gi += 1
                lines_out.append(f'  {m}.lean:{n} [{d}] decide #{gi}: {g}')
    decls_here = set(decl_of[k] for k in decl_of if k[0] == m)
    for d in GOALS:
        if d in decls_here and d not in dec:
            problems.append(f'{d}: goals listed but no decide found')
counts = {}
for line in lines_out:
    mm = re.match(r'  (\w+)\.lean:\d+ \[[^\]]+\] (decide|show)', line)
    if mm:
        counts[(mm.group(1), mm.group(2))] = counts.get((mm.group(1), mm.group(2)), 0) + 1
lines_out.append('  totals per module and token (each decide occurrence counted once; show lines counted once each): ' +
                 ', '.join(f'{k[0]} {k[1]} {v}' for k, v in sorted(counts.items())))
def table(rows, title, mention):
    lines_out.extend(['', title])
    matched = set()
    for m, d, pat, role in rows:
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
            if mention(decl_of.get((m, n)), cl) and (m, n) not in matched:
                problems.append(f'{m}.lean:{n} [{decl_of.get((m, n))}] not in the table: {cl.strip()[:80]}')
table(SITES, 'PART 2: every code line where a hypothesis or goal of type AllOddCornerFreeResidual, BlankResidualOccurrence or '
      'StageAnchorFree occurs (statement, introduction, destructuring, projection, application, goal split), with the '
      'components used.',
      lambda d, cl: any(re.search(r'(?<![\w.])' + re.escape(h) + r'(?![\w])', cl) for h in HYP.get(d, [])) or
      any(re.search(r'(?<![\w.])' + p + r'(?![\w])', cl) for p in PRED))
table(APPL, 'PART 3: every code line that applies lapSymbols or lapVisited, unfolds lapSymbols in a `show`, or names Exchanged, '
      'exchanged_iff, AttachedAt, OnCompanion or CompanionCell, with the field it concerns.',
      lambda d, cl: any(re.search(r'(?<![\w.])' + w + r'(?![\w])', cl) for w in WORDS3) or
      re.search(r'\bshow blankStage1[123] x \+ increment', cl) is not None)
proj = []
for m in MODS:
    lines, clines = code_lines[m]
    for n, cl in enumerate(clines, 1):
        for mm in re.finditer(r'\)\.(\d)(\.\d)?|\b(h\w*)\.(\d)(\.\d)?', cl):
            proj.append((m, n, mm.group(0)))
        if '.2.2' in cl and m == R:
            problems.append(f'{m}.lean:{n} contains a .2.2 projection')
lines_out += ['', 'Numeric projections in the code of the new modules (.1, .2, .2.1, ...): ' +
              (', '.join(f'{m}.lean:{n} {t}' for m, n, t in proj) if proj else 'none')]
lines_out += ['', 'The predicate names AllOddCornerFreeResidual / BlankResidualOccurrence / StageAnchorFree in the CODE of '
              'BlankStage1213.lean (expected none): ' +
              str([n for n, cl in enumerate(code_lines[B][1], 1) if any(re.search(r'\b' + p + r'\b', cl) for p in PRED)])]
lines_out += ['', 'files opened: ' + ', '.join(opened)]
lines_out += ['', 'PROBLEMS: ' + ('none' if not problems else '; '.join(problems)),
              'EVALUATION SITES ' + ('PASS' if not problems else 'FAIL')]
open(out, 'w', encoding='utf-8').write('\n'.join(lines_out) + '\n')
print('\n'.join(lines_out))
sys.exit(0 if not problems else 1)
