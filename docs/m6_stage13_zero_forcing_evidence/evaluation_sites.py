"""Evaluation-site listing (brief step 5(a)) of the m6-stage13-zero-forcing milestone. Written by this milestone's agent
from the brief's specification (the previous milestone's evaluation_sites.py was consulted only for its layout). Reads
exactly the two module files named on the command line (printed at the end); runs no Lean; writes the listing to the
given path; exit 0 iff every check below holds.

Part 1. Every code line (outside comments and docstrings) of the two modules containing one of the whole words
`decide`, `rfl`, `show`, `unfold`, `simp`, `omega`, `cases`, `rcases`, `rintro`, `obtain`, `by_cases`, `set_option`,
with its module, line number and declaration. For every `decide` the proposition it decides is EXTRACTED from the
`(by decide : …)` text (balanced parentheses); a `decide` not of that form is a problem. Every other listed line must
have an entry in the table ROLES below (declaration, substring, role), and every ROLES entry must match exactly one
listed line: the role says what the step does and, for case splits, on what kind of term (Side, Parity, Bool, or a
proposition about curve connectivity).
Part 2. By a tokenizer over the text outside comments, every identifier of each module that is on the list of the
brief's §0 (E1) (history-dependent objects, explicit tables by name pattern), is one of the inputs of §0 (E2), or is
one of the six new definitions, with the declarations that use it and the number of occurrences.
Usage: python3 -I evaluation_sites.py <PairChangeConstraints.lean> <Stage13ZeroForcing.lean> <out file>"""
import re, sys
m1_path, m2_path, outp = sys.argv[1:4]
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
TOKS = ['decide', 'rfl', 'show', 'unfold', 'simp', 'omega', 'cases', 'rcases', 'rintro', 'obtain', 'by_cases',
        'set_option']
CORNER = 'the reviewed `IsCornerCell V x` of an arbitrary V: a Bool equation `V x = true`, two sides with Side disequalities, two Bool equations'
ROLES = [
    ('changeMask_iff_exists_side_eq_one', 'rcases entry_sides_of_changeMask', 'case split on the disjunction of two Parity-equation conjunctions given by entry_sides_of_changeMask (labels of an arbitrary ε at an arbitrary cell)'),
    ('changeMask_iff_exists_side_eq_one', 'rintro ⟨s, hs⟩', 'destructures `∃ s : Side, ε ⟨x, s⟩ = 1` (an arbitrary ε)'),
    ('changeMask_iff_exists_side_eq_one', 'rcases arcEntry_mem', 'case split on the Side-equation disjunction of the reviewed arcEntry_mem (arcEntry s = s or = the mate of s), arbitrary tile'),
    ('changeMask_iff_exists_side_eq_one', 'rcases (entry_iff_pair', 'case split on the Side-equation disjunction of the reviewed entry_iff_pair (the entry side of the arc is the first or the second entry side)'),
    ('changeMask_odd_of_support_odd', 'rcases entry_sides_of_changeMask', 'case split on the Parity-equation disjunction of entry_sides_of_changeMask (arbitrary ε)'),
    ('connected_or_of_pairChange_eq_one', 'by_cases h1', 'case split on the proposition `(tiling σ).CurveConnected p q` (arbitrary σ, p, q)'),
    ('connected_or_of_pairChange_eq_one', 'by_cases h2', 'case split on the proposition `(tiling σ).CurveConnected (reflectHalfEdge p) q`'),
    ('pairChange_eq_one_iff', 'rintro (h | h)', 'destructures the disjunction K ∪ ςK of curve-connectivity propositions'),
    ('pairChange_support_odd', 'rcases connected_or_of_pairChange_eq_one', 'case split on the curve-connectivity disjunction (K or ςK)'),
    ('oneArcOn_of_connected_of_odd', 'rcases (entry_iff_pair', 'case split on the Side-equation disjunction of entry_iff_pair'),
    ('pairChange_not_bothArcs', 'rcases k1 with', 'the four cases (K,K), (K,ςK), (ςK,K), (ςK,ςK) of the two curve-connectivity disjunctions: the both-arcs case treated explicitly'),
    ('positionCount_emod_two_of_alternatingSum', 'by_cases h : P a', 'case split on the arbitrary proposition P a'),
    ('positionCount_emod_two_of_alternatingSum', 'omega', 'linear arithmetic on the atoms positionCount L P and positionCount L Q (arbitrary L, P, Q) from h : 0 % 2 = ↑(positionCount L P + positionCount L Q) % 2'),
    ('entryLabelSum_eq_one_of_changeMask', 'omega', 'linear arithmetic on the atom entryLabelSum ε x (arbitrary ε, x) from h : entryLabelSum ε x = 1 + 2 * 0'),
    ('entryLabelSum_eq_zero_of_not_changeMask', 'omega', 'linear arithmetic on the atom entryLabelSum ε x (arbitrary ε, x) from h : entryLabelSum ε x = 0 + 2 * 0'),
    ('isCornerCell_reflect', 'rintro x ⟨hx', 'destructures ' + CORNER),
    ('stage13Change_candidate', 'show pairChange', 'opens the new definition stage13Change (D1) in the goal; nothing else'),
    ('stage13Change_admissible', 'show AdmissibleChange', 'opens the new definition stage13Change (D1) in the goal; nothing else'),
    ('stage13Change_reflect', 'show ∀ q', 'opens the new definition stage13Change (D1) in the goal; nothing else'),
    ('stage13Change_zero_of_meetsLine', 'show ∀ q', 'opens the new definition stage13Change (D1) in the goal; nothing else'),
    ('stage13_candidate_mirror_no_common_cell', 'obtain', 'destructures the reviewed input stage13_candidate_residual (AllOddCornerFreeResidual: five propositions); keeps the above-line clause'),
    ('stage13Change_support_odd', 'obtain', 'destructures stage13_candidate_residual; keeps the all-odd clause'),
    ('stage13_candidate_oneArc', 'obtain', 'destructures stage13_candidate_residual; keeps the all-odd clause'),
    ('stage13_candidate_mirror_oneArc', 'obtain', 'destructures stage13_candidate_residual; keeps the all-odd clause'),
    ('stage13Change_not_bothArcs', 'obtain', 'destructures stage13_candidate_residual; keeps the above-line and all-odd clauses'),
    ('stage13Change_corner_zero', 'obtain', 'destructures stage13_candidate_residual; keeps the corner-free clause'),
    ('stage13Alternative_ne', 'show changedField', 'opens the new definitions stage13Alternative (D6) and stage13Change (D1) in the goal; nothing else'),
    ('stage13Alternative_ne', 'obtain', 'destructures the conclusion of the reviewed symmetric_alternative_of_not_meetsLine (a conjunction); keeps σ′ ≠ σ'),
    ('stage13Alternative_reflInvariant', 'show ReflInvariant', 'opens D6 and D1 in the goal; nothing else'),
    ('stage13Alternative_reflInvariant', 'obtain', 'destructures symmetric_alternative_of_not_meetsLine; keeps ReflInvariant σ′'),
    ('stage13Alternative_rotor', 'show ∀ x', 'opens D6 and D1 in the goal; nothing else'),
    ('stage13Alternative_rotor', 'obtain', 'destructures symmetric_alternative_of_not_meetsLine; keeps the rotor equality'),
    ('stage13Alternative_tiling', 'show tiling', 'opens D6 and D1 in the goal; nothing else'),
    ('stage13Alternative_tiling', 'obtain', 'destructures symmetric_alternative_of_not_meetsLine; keeps the tiling equality'),
    ('stage13Alternative_stageRecord', 'show stageRecord', 'opens D6 and D1 in the goal; nothing else (stageRecord is carried, not opened)'),
    ('stage13Alternative_stageRecord', 'obtain', 'destructures symmetric_alternative_of_not_meetsLine; keeps the record equality'),
    ('stage13_origin_label', 'obtain', 'destructures the reviewed input blankResidualOccurrence_thirteen (BlankResidualOccurrence 13 p: `13 % 2 = 1 ∧ …`); keeps its first clause, 13 % 2 = 1'),
    ('stage13Alternative_certificate', 'obtain', 'destructures symmetric_alternative_of_not_meetsLine; keeps the certificate C′ and its label identities'),
]
E1_NAMES = {'lapIter', 'visitedIter', 'lapSymbols', 'lapVisited', 'visitCount', 'increment', 'itinerary', 'Exchanged',
            'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'CompanionCell', 'stageRecord', 'stageCertificate',
            'historyParity', 'countersIter', 'W', 'returnTime', 'blankCore', 'blankEast', 'blankRing', 'blankTwo12',
            'blankOne12', 'stage13Corners', 'stage13Nearby', 'loopHalfEdges'}
E1_PATTERNS = [r'^blankStage', r'Trace$']
E2_NAMES = {'stage13Candidate', 'stage13_candidate_residual', 'stage13_candidate_stageAnchorFree',
            'stage13_candidate_not_meetsLine', 'blankResidualOccurrence_thirteen', 'lapIter_reflect',
            'visitedIter_reflect', 'blank_reflInvariant', 'emptyVisited_reflInvariant', 'blank_blockAligned',
            'stageCertificate', 'originIter_odd', 'originIter_eq', 'blank', 'emptyVisited', 'originIter'}
NEWDEFS = {'stage13Change', 'stage13Alternative', 'C13', 'Z13', 'HC13', 'Cor13'}
def decided_texts(line):
    res, i = [], 0
    while True:
        k = line.find('(by decide :', i)
        if k < 0:
            return res
        depth, j = 0, k
        while j < len(line):
            if line[j] == '(':
                depth += 1
            elif line[j] == ')':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        res.append(line[k + len('(by decide :'):j].strip())
        i = j + 1
fail = 0
L = ['Evaluation-site listing (evaluation_sites.py, python3 -I). It read exactly: %s and %s. No Lean was run.' % (m1_path, m2_path), '']
used_roles = {i: 0 for i in range(len(ROLES))}
for tag, path in (('PairChangeConstraints', m1_path), ('Stage13ZeroForcing', m2_path)):
    src = rd(path)
    lines = src.split('\n')
    code = strip_comments(src).split('\n')
    L.append('== Part 1, %s.lean: code lines with %s' % (tag, ' / '.join('`%s`' % t for t in TOKS)))
    current, n_sites = None, 0
    idents = {}
    for n, cl in enumerate(code, 1):
        g = gen.match(lines[n - 1])
        if g:
            current = g.group(1)
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", cl):
            for part in [tok] + tok.split('.'):
                if part in E1_NAMES or part in E2_NAMES or part in NEWDEFS or any(re.search(p, part) for p in E1_PATTERNS):
                    idents.setdefault(part, {}).setdefault(current, 0)
                    idents[part][current] += 1
                    break
        hits = [t for t in TOKS if re.search(r'(?<![\w.])' + t + r'(?![\w])', cl)]
        if not hits:
            continue
        n_sites += 1
        L.append('  line %d in %s [%s]: %s' % (n, current, ','.join(hits), cl.strip()[:150]))
        if 'decide' in hits:
            ds = decided_texts(cl)
            nd = len(re.findall(r'(?<![\w.])decide(?![\w])', cl))
            if len(ds) != nd:
                L.append('    PROBLEM: a `decide` not of the form `(by decide : …)`'); fail += 1
            for d in ds:
                L.append('    decides the closed proposition: %s' % d)
        others = [t for t in hits if t != 'decide']
        if others:
            ms = [i for i, (dn, sub, _) in enumerate(ROLES) if dn == current and sub in cl]
            if len(ms) != 1:
                L.append('    PROBLEM: %d role entries match this line' % len(ms)); fail += 1
            for i in ms:
                used_roles[i] += 1
                L.append('    role: %s' % ROLES[i][2])
    L.append('  (%d listed lines)' % n_sites)
    L.append('== Part 2, %s.lean: identifiers (outside comments) of §0 (E1), of §0 (E2) or among the six new definitions' % tag)
    if not idents:
        L.append('  none')
    for k in sorted(idents):
        kind = ('new definition' if k in NEWDEFS else 'E2 input / general fact' if k in E2_NAMES else 'E1')
        L.append('  %-36s (%s) used in: %s' % (k, kind, ', '.join('%s ×%d' % (d, c) for d, c in idents[k].items())))
    L.append('')
bad = [ROLES[i][:2] for i, c in used_roles.items() if c != 1]
L.append('ROLES entries not matching exactly one listed line: %s' % (bad or 'none'))
fail += bool(bad)
L.append('files opened (%d):' % len(OPENED))
L += ['  ' + p for p in OPENED]
L.append('EVALUATION SITES ' + ('PASS' if fail == 0 else 'FAIL (%d)' % fail))
open(outp, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('\n'.join(L))
sys.exit(0 if fail == 0 else 1)
