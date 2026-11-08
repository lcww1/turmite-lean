"""Correspondence checks of the m6-curve-tracing statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_curve_tracing_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives
a nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data.

Data: the printed statements docs/m6_curve_tracing_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_curve_tracing_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_blank_replay_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks); the six new
modules TurmiteLean/Parity/{SymbolTable,TableTrace,TableTraceCorrespondence,TableLap,TablePipeline,
TableCandidateCurves}.lean; the reviewed TurmiteLean/Parity/ReplayTraversal.lean (the closure test of the reused
replay); and the report docs/m6_curve_tracing_report.md (scope sentences only).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1`/`c.2` as `c.fst`/`c.snd`, `x ∉ L` as `¬x ∈ L`, and
`∃ v ∈ X, P` as `∃ v, v ∈ X ∧ P`. A source block is the text of a declaration from its keyword line to the next blank
line (its docstring, which precedes the keyword line, is excluded). One adaptation of the brief's forbidden-token list:
the semantic predicate is matched as the whole word `\\bExchanged\\b`, so that the operational name `tableExchanged`
(the computed decision) is not mistaken for it.

The commission's audit list (item 7): (a) operational purity — source blocks, printed signatures, exact kernel-audit
lines; (b) directed closure; (c) paths leaving the support cover; (d) duplicate cells versus duplicate directed
states; (e) incomplete-lap propagation; (f) full-field equality after the lap; (g) no chosen period or budget among
the inputs; (h) the snapshot adapter; (i) the j/j+1 timestamps and the C2 plug; (j) the reviewed blocks byte-identical
to the prior evidence's; (k) scope sentences in the module headers and in the report; (l) no evaluation, no
placeholder, imports and declaration counts."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('SymbolTable', 'TableTrace', 'TableTraceCorrespondence', 'TableLap', 'TablePipeline', 'TableCandidateCurves')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
strip = lambda t: t.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
ok = True; npass = 0; nfail = 0
def report(label, cond):
    global ok, npass, nfail
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
    if cond: npass += 1
    else: nfail += 1
def raw_blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :(.*)$', line)
        if m and not line.startswith(' '):
            cur = m.group(1); out[cur] = [line]
        else:
            out[cur].append(line)
    return out
EV = root/'docs/m6_curve_tracing_evidence'; PRIOR = root/'docs/m6_blank_replay_evidence'
RB = raw_blocks(EV/'theorem_statements.txt'); PB = raw_blocks(PRIOR/'theorem_statements.txt')
PS = {k: strip(norm(' '.join([re.match(r'^@?TurmiteLean\.Parity\.\S+ :(.*)$', v[0]).group(1)] + v[1:])))
      for k, v in RB.items()}
def audit(path):
    out = {}
    for l in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r"^'(TurmiteLean\.Parity\.\S+)' (.*)$", l)
        assert m, l
        out[m.group(1)[len('TurmiteLean.Parity.'):]] = m.group(2)
    return out
KA = audit(EV/'kernel_axiom_audit.txt'); KP = audit(PRIOR/'kernel_axiom_audit.txt')
def block(name, kw, text=None):
    text = src if text is None else text
    m = re.search(r'(?m)^(?:@\[[^\]]*\] )?' + kw + r' ' + re.escape(name) + r'(?=[\s(\[{:])', text)
    assert m, (kw, name)
    rest = text[m.start():]
    e = re.search(r'\n\n', rest)
    return rest[:e.start()] if e else rest
def proof(name):
    b = norm(block(name, 'theorem'))
    return b.split(':=', 1)[1] if ':=' in b else ''
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
FORB = re.compile(r'returnTime|lapIter|lapSymbols|visitedIter|visitCount|OnGamma|OnCompanion|GammaCell|CompanionCell|'
                  r'\bExchanged\b|CurveConnected|\bLap\b|CurvePeriod|itinerary|Classical|choose|choice|noncomputable|'
                  r'StoredArcState|RealisesArcs|OracleCorrect|rotorLookup|exploration|observation|historyParity|Certificate|'
                  r'\bW\b|\bstep\b|\brun\b|blankReplayFirstExit|blankReplayInspected|budget|visited|parities|heading')
ALLOW = {'SymbolTable', 'List', 'Cell', 'Nat', 'Side', 'LatticeHalfEdge', 'Tile', 'Option', 'Visit', 'ReplayResult',
         'StoredArc', 'Bool', 'Symbol', 'Fin', 'SymbolField', 'TableLapOutcome', 'TablePipelineOutcome', 'BlankReplayState',
         'Prod', 'D'}
# ---------------------------------------------------------------------------------------------------------------
print('(a) operational purity: source blocks, printed signatures, exact kernel-audit lines')
OPS = {'tableSymbols': PROP, 'tableOfSnapshot': FREE, 'tableTile': PROP, 'tableTiles': PROP, 'tableVisit': PROP,
       'tableTraceFrom': PROP, 'tableTrace': PROP, 'tableOriginTrace': PROP, 'tracePassCount': FREE, 'traceCells': FREE,
       'traceCountOne': FREE, 'traceArcs': FREE, 'tableLapCover': FREE, 'tableLapTable': PROP, 'tableExchanged': PROP,
       'tableExchangedList': PROP, 'tableLap': PROP, 'tablePipeline': PROP}
for n, exp in OPS.items():
    b = block(n, 'def')
    report(f'{n}: source block ({len(b.splitlines())} lines) contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    sig = PS.get(n, '')
    caps = set(re.findall(r"(?<![\w.'])[A-Z][\w₀-₉']*", sig))
    report(f'{n}: printed signature mentions only the permitted types and no forbidden name: {sig}',
           sig != '' and caps <= ALLOW and not FORB.findall(sig) and not re.search(r'\bProp\b|WalkerState|Counters|Rotor\b', sig))
    report(f'{n}: kernel-audit line is exactly "{exp}" (actual: "{KA.get(n)}")', KA.get(n) == exp)
TYPES = [('structure', 'SymbolTable'), ('inductive', 'TableLapOutcome'), ('inductive', 'TablePipelineOutcome')]
for kw, n in TYPES:
    b = block(n, kw)
    report(f'{kw} {n}: source block contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    report(f'{kw} {n}: kernel-audit line "{FREE}"', KA.get(n) == FREE)
CTORS = ['SymbolTable.mk', 'TableLapOutcome.incomplete', 'TableLapOutcome.complete', 'TablePipelineOutcome.firstIncomplete',
         'TablePipelineOutcome.secondIncomplete', 'TablePipelineOutcome.complete']
report('every constructor of the three data types depends on no axioms: ' + str({c: KA.get(c) for c in CTORS}),
       all(KA.get(c) == FREE for c in CTORS))
fields = re.findall(r'(?m)^  (\w+) : (.*)$', block('SymbolTable', 'structure'))
report(f'SymbolTable fields are exactly the cover list and the entries indexed by the member subtype of the cover: {fields}',
       fields == [('cover', 'List Cell'), ('entry', '{x : Cell // x ∈ cover} → Symbol')])
report('the rows are finite: tableRows_enumeration prints an explicit enumeration of length |cover|',
       PS.get('tableRows_enumeration') == '∀ (F : SymbolTable), ∃ rows, rows.length = F.cover.length ∧ ∀ (y : { x // x ∈ F.cover }), y ∈ rows')
props = [n for n, e in OPS.items() if e == PROP]
print(f'   exceptions to "{FREE}": {len(props)} {props} — each [propext] only')
readers = ['tableSymbols', 'tableTile', 'tableTiles', 'tableVisit', 'tableTraceFrom', 'tableTrace', 'tableOriginTrace',
           'tableLapTable', 'tableExchanged', 'tableLap']
report('the propext of the operational layer enters only through the reviewed blank start: tableSymbols decodes `blank x` off '
       'the cover (blank is [propext], as the reviewed blankReplaySymbols), and every other [propext] operational definition '
       'reads tableSymbols or a definition that reads it',
       KA.get('blank') == PROP and KA.get('blankReplaySymbols') == PROP and KA.get('blankReplayMemDec') == FREE
       and 'else blank x' in block('tableSymbols', 'def')
       and all(any(re.search(r'\b' + r + r'\b', block(n, 'def').split(':=', 1)[1]) for r in readers if r != n)
               for n in props if n != 'tableSymbols')
       and all(not any(re.search(r'\b' + r + r'\b', block(n, 'def').split(':=', 1)[1]) for r in readers)
               for n, e in OPS.items() if e == FREE))
report('the decoder decides cover membership with the reviewed structural blankReplayMemDec (a local high-priority instance '
       'in the module of every operational dite on a cell list), never core\'s propext/Quot.sound decision',
       'attribute [local instance high] blankReplayMemDec' in mods['SymbolTable'] and 'if h : x ∈ F.cover' in block('tableSymbols', 'def')
       and not [m for m in modules if m != 'SymbolTable' and re.search(r'if h\s*:\s*\S+ ∈', mods[m])])
# ---------------------------------------------------------------------------------------------------------------
print('(b) directed closure')
rt = (root/'TurmiteLean/Parity/ReplayTraversal.lean').read_text(encoding='utf-8')
rf = norm(block('replayFrom', 'def', rt))
report('the reused replayFrom closes on equality of the next DIRECTED state with e₀ (a LatticeHalfEdge), never a cell',
       'if cross ⟨e.cell, t.mate e.side⟩ = e₀ then ⟨.closed, ⟨e, t⟩ :: path⟩' in rf and '.cell = e₀' not in rf and 'e₀.cell' not in rf)
report('replayFrom\'s initial state e₀ is a LatticeHalfEdge (printed signature)',
       PS.get('replayFrom') == '(Cell → Option Tile) → LatticeHalfEdge → Nat → LatticeHalfEdge → List Visit → ReplayResult')
report('the generic tracer IS the reviewed replay over the total table',
       norm(block('tableTraceFrom', 'def')).endswith(':= replayFrom (tableTiles F) e₀ fuel e path')
       and norm(block('tableTrace', 'def')).endswith(':= replay (tableTiles F) e₀ fuel')
       and norm(block('tableOriginTrace', 'def')).endswith(':= tableTrace F axisEdge fuel'))
report('tableTraceFrom_closed closes on the directed equation Q e = e₀; tableTraceFrom_cont continues on Q e ≠ e₀',
       '(tiling (tableSymbols F)).curveGraph.Q e = e₀ → tableTraceFrom F e₀ (fuel + 1) e path = { outcome := ReplayOutcome.closed, path := tableVisit F e :: path }' in PS.get('tableTraceFrom_closed', '')
       and '(tiling (tableSymbols F)).curveGraph.Q e ≠ e₀ → tableTraceFrom F e₀ (fuel + 1) e path = tableTraceFrom F e₀ fuel ((tiling (tableSymbols F)).curveGraph.Q e) (tableVisit F e :: path)' in PS.get('tableTraceFrom_cont', ''))
report('tableTrace_closed_iff: closed iff a POSITIVE iterate within the fuel returns to the initial directed half-edge',
       PS.get('tableTrace_closed_iff') == '∀ (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat), (tableTrace F e₀ fuel).outcome = '
       'ReplayOutcome.closed ↔ ∃ n, 0 < n ∧ n ≤ fuel ∧ (tiling (tableSymbols F)).curveGraph.power n e₀ = e₀')
report('tableTrace_closed_first_return: the recorded length is the FIRST positive return (no smaller positive iterate returns)',
       PS.get('tableTrace_closed_first_return', '').endswith('0 < (tableTrace F e₀ fuel).path.length ∧ (tableTrace F e₀ fuel).path.length ≤ fuel ∧ '
       '(tiling (tableSymbols F)).curveGraph.power (tableTrace F e₀ fuel).path.length e₀ = e₀ ∧ ∀ (m : Nat), 0 < m → '
       'm < (tableTrace F e₀ fuel).path.length → (tiling (tableSymbols F)).curveGraph.power m e₀ ≠ e₀'))
report('tableOriginTrace_nodup and tableTrace_nodup_of_period: no repeated DIRECTED state (List.map Visit.state …).Nodup',
       '(List.map Visit.state (tableOriginTrace F fuel).path).Nodup' in PS.get('tableOriginTrace_nodup', '')
       and '(List.map Visit.state (tableTrace F e₀ fuel).path).Nodup' in PS.get('tableTrace_nodup_of_period', ''))
report('a closed path is exactly one directed period, the closing arrival not recorded again (tableTrace_path_of_period, '
       'tableOriginTrace_path: oldest first, states Q^0 … Q^(L-1))',
       PS.get('tableTrace_path_of_period', '').endswith('(tableTrace F e₀ fuel).path.reverse = List.map (fun k => tableVisit F '
       '((tiling (tableSymbols F)).curveGraph.power k e₀)) (List.range L.length)')
       and PS.get('tableOriginTrace_path', '').endswith('(tableOriginTrace F fuel).path.reverse = List.map (fun k => tableVisit F '
       '(itinerary (tableSymbols F) k)) (List.range lap.length)'))
report('stability of a closed result under larger fuel (tableTrace_stable, tableOriginTrace_stable)',
       PS.get('tableTrace_stable', '').endswith('(tableTrace F e₀ fuel).outcome = ReplayOutcome.closed → fuel ≤ fuel\' → tableTrace F e₀ fuel\' = tableTrace F e₀ fuel')
       and PS.get('tableOriginTrace_stable', '').endswith('(tableOriginTrace F fuel).outcome = ReplayOutcome.closed → fuel ≤ fuel\' → tableOriginTrace F fuel\' = tableOriginTrace F fuel'))
# ---------------------------------------------------------------------------------------------------------------
print('(c) paths leaving the support cover')
report('tableTiles is the TOTAL table fun x => some (tableTile F x)',
       norm(block('tableTiles', 'def')).endswith(':= fun x => some (tableTile F x)'))
for n in ['tableTile', 'tableTiles', 'tableTraceFrom', 'tableTrace', 'tableOriginTrace']:
    b = block(n, 'def')
    report(f'{n}: source block mentions neither the cover nor a membership test', 'cover' not in b and '∈' not in b)
report('tableTile reads only the decoded symbol and the public tile rule',
       norm(block('tableTile', 'def')).endswith(':= Tile.ofRotor (oddColour x) (rotorOf (tableSymbols F x))')
       and PS.get('tableTile_eq') == '∀ (F : SymbolTable) (x : Cell), tableTile F x = tiling (tableSymbols F) x')
report('outside the cover the decoded symbol is known: the blank symbol (tableSymbols_of_not_mem), rotor left',
       PS.get('tableSymbols_of_not_mem') == '∀ (F : SymbolTable) (x : Cell), ¬x ∈ F.cover → tableSymbols F x = blank x'
       and PS.get('tableSymbols_rotor_of_not_mem') == '∀ (F : SymbolTable) (x : Cell), ¬x ∈ F.cover → rotorOf (tableSymbols F x) = Rotor.left')
report('the missing-geometry branch is impossible: tableTraceFrom_not_missing prints ≠ ReplayOutcome.missing',
       PS.get('tableTraceFrom_not_missing', '').endswith('(tableTraceFrom F e₀ fuel e path).outcome ≠ ReplayOutcome.missing e\'')
       and PS.get('tableOriginTrace_not_missing', '').endswith('(tableOriginTrace F fuel).outcome ≠ ReplayOutcome.missing e'))
report('every outcome is closed or explicitly exhausted (tableTraceFrom_outcome, tableOriginTrace_outcome)',
       PS.get('tableOriginTrace_outcome') == '∀ (F : SymbolTable) (fuel : Nat), (tableOriginTrace F fuel).outcome = ReplayOutcome.closed '
       '∨ ∃ e, (tableOriginTrace F fuel).outcome = ReplayOutcome.exhausted e')
report('no first-exit stopping rule or inside test of the blank walker replay anywhere in the six modules',
       not re.search(r'blankReplayFirstExit|blankReplayInside|blankReplayInspected', src))
report('termination needs no confinement: finite rotor support is PROVED from the representation, and every component is finite',
       PS.get('tableSymbols_finiteRotorSupport') == '∀ (F : SymbolTable), FiniteRotorSupport (tableSymbols F)'
       and PS.get('tableSymbols_componentFinite') == '∀ (F : SymbolTable) (p : LatticeHalfEdge), FinitePorts { q // (tiling (tableSymbols F)).CurveConnected p q }'
       and 'component_finite_of_finiteRotorSupport' in norm(block('tableSymbols_componentFinite', 'theorem'))
       and 'finitePorts_mono' in norm(block('tableSymbols_finiteRotorSupport', 'theorem')))
# ---------------------------------------------------------------------------------------------------------------
print('(d) duplicate cells versus duplicate directed states')
report('tracePassCount counts recorded states by CELL (a cell may be passed twice)',
       norm(block('tracePassCount', 'def')).endswith(':= r.path.countP (fun v => decide (v.state.cell = x))'))
report('tableOriginTrace_passCount prints = visitCount (tableSymbols F) x on every cell',
       PS.get('tableOriginTrace_passCount', '').endswith('∀ (x : Cell), tracePassCount (tableOriginTrace F fuel) x = visitCount (tableSymbols F) x'))
report('a count may be 2 (tableOriginTrace_passCount_le_two from the reviewed visitCount_le_two; tableOriginTrace_passCount_two_iff)',
       PS.get('tableOriginTrace_passCount_le_two', '').endswith('tracePassCount (tableOriginTrace F fuel) x ≤ 2')
       and 'visitCount_le_two' in proof('tableOriginTrace_passCount_le_two')
       and PS.get('tableOriginTrace_passCount_two_iff', '').endswith('tracePassCount (tableOriginTrace F fuel) x = 2 ↔ ∀ (s : Side), OnGamma (tableSymbols F) { cell := x, side := s }'))
report('the nodup theorem is about directed states (Visit.state), and traceCountOne_nodup is unconditional',
       'List.map Visit.state' in PS.get('tableOriginTrace_nodup', '') and PS.get('traceCountOne_nodup') == '∀ (r : ReplayResult), (traceCountOne r).Nodup')
report('the count-one list is exactly the cells passed once (tableOriginTrace_countOne)',
       PS.get('tableOriginTrace_countOne', '').endswith('∀ (x : Cell), x ∈ traceCountOne (tableOriginTrace F fuel) ↔ visitCount (tableSymbols F) x = 1'))
report('the half-edge conversion is proved: OnGamma q iff q is a recorded state or the in-cell mate of one',
       PS.get('tableOriginTrace_halfEdge', '').endswith('∀ (q : LatticeHalfEdge), OnGamma (tableSymbols F) q ↔ ∃ v, v ∈ (tableOriginTrace F fuel).path ∧ '
       '(v.state = q ∨ v.state = (tiling (tableSymbols F)).internal q)')
       and PS.get('tableOriginTrace_mem', '').endswith('∀ (v : Visit), v ∈ (tableOriginTrace F fuel).path ↔ TruchetOrientation.isEntry v.state = true ∧ '
       'OnGamma (tableSymbols F) v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell'))
report('the captured arcs are the registered origin-curve arcs arcsOf (tiling σ) (OnGamma σ)',
       PS.get('tableOriginTrace_arcs', '').endswith('∀ (a : StoredArc), a ∈ traceArcs (tableOriginTrace F fuel) ↔ arcsOf (tiling (tableSymbols F)) (OnGamma (tableSymbols F)) a'))
# ---------------------------------------------------------------------------------------------------------------
print('(e) incomplete-lap propagation')
lb = norm(block('tableLap', 'def'))
report(f'tableLap matches on the origin trace\'s outcome; only the .closed arm forms the lap table; the other arms carry the trace: {lb}',
       lb == 'def tableLap (F : SymbolTable) (fuel : Nat) : TableLapOutcome := match (tableOriginTrace F fuel).outcome with | .closed => '
       '.complete (tableOriginTrace F fuel) (tableLapTable F (tableOriginTrace F fuel)) | .exhausted _ => .incomplete (tableOriginTrace F fuel) '
       '| .missing _ => .incomplete (tableOriginTrace F fuel)')
ctl = re.findall(r'(?m)^  \| (\w+)', block('TableLapOutcome', 'inductive'))
ctp = re.findall(r'(?m)^  \| (\w+)', block('TablePipelineOutcome', 'inductive'))
report(f'TableLapOutcome has exactly the two constructors incomplete, complete: {ctl}', ctl == ['incomplete', 'complete'])
report(f'TablePipelineOutcome has exactly the three constructors firstIncomplete, secondIncomplete, complete: {ctp}',
       ctp == ['firstIncomplete', 'secondIncomplete', 'complete'])
pb = norm(block('tablePipeline', 'def'))
report(f'tablePipeline propagates an incomplete lap and runs the SAME origin tracer, with the same fuel, on the computed table: {pb}',
       pb == 'def tablePipeline (F : SymbolTable) (fuel : Nat) : TablePipelineOutcome := match tableLap F fuel with | .incomplete r₁ => '
       '.firstIncomplete r₁ | .complete r₁ F₁ => match (tableOriginTrace F₁ fuel).outcome with | .closed => .complete r₁ F₁ (tableOriginTrace F₁ fuel) '
       '| .exhausted _ => .secondIncomplete r₁ F₁ (tableOriginTrace F₁ fuel) | .missing _ => .secondIncomplete r₁ F₁ (tableOriginTrace F₁ fuel)')
for n in ['tableLap_incomplete_spec', 'tablePipeline_firstIncomplete_spec', 'tablePipeline_secondIncomplete_spec']:
    s = PS.get(n, '')
    report(f'{n} prints ReplayOutcome.exhausted, .length = fuel and the retained first-fuel partial path',
           'ReplayOutcome.exhausted e' in s and '.path.length = fuel' in s and '.path.reverse = List.map (fun k => tableVisit' in s
           and '(List.range fuel)' in s)
report('a lap is complete exactly when the origin trace closes (tableLap_complete_iff); the pipeline completes exactly when both close',
       PS.get('tableLap_complete_iff') == '∀ (F : SymbolTable) (fuel : Nat), (∃ r F\', tableLap F fuel = TableLapOutcome.complete r F\') ↔ '
       '(tableOriginTrace F fuel).outcome = ReplayOutcome.closed'
       and PS.get('tablePipeline_complete_iff', '').endswith('↔ (tableOriginTrace F fuel).outcome = ReplayOutcome.closed ∧ '
       '(tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel).outcome = ReplayOutcome.closed'))
report('an exhausted trace retains exactly the first fuel directed states (tableTrace_exhausted_eq, tableOriginTrace_exhausted_path)',
       PS.get('tableTrace_exhausted_eq', '').endswith('tableTrace F e₀ fuel = { outcome := ReplayOutcome.exhausted ((tiling (tableSymbols F)).curveGraph.power fuel e₀), '
       'path := (List.map (tableVisit F) (orbitSegment (tiling (tableSymbols F)) e₀ 0 fuel)).reverse }'))
# ---------------------------------------------------------------------------------------------------------------
print('(f) full-field equality after the lap')
report('tableLapTable_symbols prints a FUNCTION equality tableSymbols (tableLapTable F …) = lapSymbols (tableSymbols F), no cell restriction',
       PS.get('tableLapTable_symbols') == '∀ (F : SymbolTable) (fuel : Nat), (tableOriginTrace F fuel).outcome = ReplayOutcome.closed → '
       'tableSymbols (tableLapTable F (tableOriginTrace F fuel)) = lapSymbols (tableSymbols F)')
report('tableLapTable_symbols_apply holds for ANY recorded result and EVERY cell, with no cover hypothesis',
       PS.get('tableLapTable_symbols_apply') == '∀ (F : SymbolTable) (r : ReplayResult) (x : Cell), tableSymbols (tableLapTable F r) x = '
       'tableSymbols F x + increment (tracePassCount r x)')
report('outside both lists the decoded lap table is blank (tableLapTable_symbols_of_not_mem)',
       PS.get('tableLapTable_symbols_of_not_mem') == '∀ (F : SymbolTable) (r : ReplayResult) (x : Cell), ¬x ∈ F.cover → ¬x ∈ traceCells r → '
       'tableSymbols (tableLapTable F r) x = blank x')
report('the lap cover is built from the input cover and the traced cells',
       norm(block('tableLapCover', 'def')).endswith(':= dedupCells (F.cover ++ traceCells r)')
       and PS.get('mem_tableLapCover') == '∀ (F : SymbolTable) (r : ReplayResult) (x : Cell), x ∈ tableLapCover F r ↔ x ∈ F.cover ∨ x ∈ traceCells r')
report('the lap table advances each decoded symbol by its captured pass count',
       'entry := fun y => tableSymbols F y.val + increment (tracePassCount r y.val)' in norm(block('tableLapTable', 'def')))
report('the exchange decision is a decided equality of rotors from the known symbol and the computed count, and agrees with Exchanged',
       norm(block('tableExchanged', 'def')).endswith(':= decide (rotorOf (tableSymbols F x + increment (tracePassCount r x)) ≠ rotorOf (tableSymbols F x))')
       and PS.get('tableExchanged_iff', '').endswith('∀ (x : Cell), tableExchanged F (tableOriginTrace F fuel) x = true ↔ Exchanged (tableSymbols F) x'))
report('the physical one-lap realisation is NOT claimed: no new statement mentions run, initial, H1 or one_lap_realisation',
       not any(re.search(r'\brun\b|\binitial\b|\bH1\b|one_lap_realisation', PS.get(n, '')) for n in PS if n not in PB))
# ---------------------------------------------------------------------------------------------------------------
print('(g) no chosen period or budget among the inputs')
for n in ['tableTraceFrom', 'tableTrace', 'tableOriginTrace', 'tableLap', 'tablePipeline']:
    s = PS.get(n, '')
    report(f'{n}: exactly one Nat argument (the public fuel) and no Lap/CurvePeriod/period/index argument: {s}',
           len(re.findall(r'\bNat\b', s)) == 1 and not re.search(r'\bLap\b|CurvePeriod|returnTime|lapIter', s))
for n in ['tableTrace_exists_fuel', 'tableOriginTrace_exists_fuel', 'tablePipeline_exists_fuel']:
    report(f'{n} prints ∃ N, ∀ (fuel : Nat), N ≤ fuel →', '∃ N, ∀ (fuel : Nat), N ≤ fuel →' in PS.get(n, ''))
report('the periods are derived INSIDE the proofs (exists_curvePeriod / exists_lap), never inputs',
       'exists_curvePeriod' in proof('tableTrace_exists_fuel') and 'exists_lap' in proof('tableOriginTrace_exists_fuel')
       and proof('tablePipeline_exists_fuel').count('exists_lap') == 2 and 'finiteRotorSupport_lap' in proof('tablePipeline_exists_fuel'))
report('the pipeline fuel convention: both origin traces use the one public fuel verbatim',
       pb.count('fuel') == 6 and 'tableLap F fuel' in pb and pb.count('tableOriginTrace F₁ fuel') == 4)
# ---------------------------------------------------------------------------------------------------------------
print('(h) the snapshot adapter')
ab = norm(block('tableOfSnapshot', 'def'))
report(f'tableOfSnapshot reads the domain list and the symbol rows only: {ab}',
       ab.endswith(':= ⟨D, st.symbols⟩') and 'symbols' in ab and not re.search(r'\b(visited|parities|cell|heading|time)\b', ab))
report('tableOfSnapshot_symbols prints = blankReplaySymbols st',
       PS.get('tableOfSnapshot_symbols') == '∀ {D : List Cell} (st : BlankReplayState D), tableSymbols (tableOfSnapshot st) = blankReplaySymbols st')
report('item 6 runs the pipeline on tableOfSnapshot c.snd only (never the candidate time c.fst)',
       all('tablePipeline (tableOfSnapshot c.snd) fuel' in PS.get(n, '') for n in ['candidate_curves', 'candidate_curves_criterion', 'candidate_curves_walker'])
       and not re.search(r'tableOfSnapshot c\.fst|tableOfSnapshot c\.1', src))
# ---------------------------------------------------------------------------------------------------------------
print('(i) the j/j+1 timestamps and the C2 plug')
cc = PS.get('candidate_curves', '')
hyp, _, concl = cc.partition('∃ j,')
report('candidate_curves: the hypotheses contain no returnTime, lapIter or index (j is bound by ∃ j in the conclusion)',
       hyp != '' and not re.search(r'returnTime|lapIter|\bj\b', hyp))
report('candidate_curves prints Γ_j for r₁, the stage j+1 for F₁ and Γ_{j+1} for r₂, and the two C2 count-one domains',
       concl.strip() == 'j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧ DescribesOrigin (lapIter j blank) r₁ ∧ tableSymbols F₁ = lapIter (j + 1) blank ∧ '
       'DescribesOrigin (lapIter (j + 1) blank) r₂ ∧ (∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧ ∀ (x : Cell), '
       'visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂')
report('candidate_curves derives j by the reviewed soundness theorem and the timestamps by the reviewed bridge and lapIter_succ\'',
       all(t in proof('candidate_curves') for t in ['blankReplay_candidate_sound_general', 'W_returnTime_symbols', "lapIter_succ'", 'tableOfSnapshot_symbols']))
crit = strip(norm(' '.join(PB['candidateCriterion_lists'])))
hL1 = '(∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ L1) →'
hL2 = '(∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2) →'
report('the two count-one domains are exactly the presentation hypotheses hL1 / hL2 of the reviewed candidateCriterion_lists '
       '(L1 := traceCountOne r₁, L2 := traceCountOne r₂)',
       hL1 in crit and hL2 in crit
       and '(∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁)' in concl
       and 'visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂' in concl)
cw = PS.get('candidate_curves_walker', '')
report('candidate_curves_walker: the timestamps T_j and T_{j+1} against the actual walker states',
       'DescribesOrigin (W blank (returnTime blank ⋯ j)).symbols r₁ ∧ tableSymbols F₁ = (W blank (returnTime blank ⋯ (j + 1))).symbols ∧ '
       'DescribesOrigin (W blank (returnTime blank ⋯ (j + 1))).symbols r₂' in cw)
ccr = PS.get('candidate_curves_criterion', '')
report('candidate_curves_criterion: RealisesArcs and RotorOracleCorrect occur as hypotheses only, and the conclusion is '
       'CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) LPi',
       'RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →' in ccr
       and ccr.endswith('(RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ↔ CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) LPi)')
       and 'candidateCriterion_lists' in proof('candidate_curves_criterion'))
report('no new query or record-reading type: no new declaration mentions Query/Transcript, no construction reads a stored-record field',
       not [n for n in PS if n not in PB and re.search(r'Query|Transcript|transcript', n)] and not re.search(r'Query|transcript', src)
       and not any(re.search(r'StoredArcState|\.F0|\.F1|rotorLookup', block(n, 'def')) for n in OPS))
# ---------------------------------------------------------------------------------------------------------------
print('(j) reviewed blocks byte-identical to the prior evidence')
REVIEWED = ['replayFrom', 'replay', 'stepTable', 'stepIterT', 'ReplayResult', 'ReplayOutcome', 'Visit', 'Visit.arc', 'arcsOf', 'OnGamma',
            'visitCount', 'lapSymbols', 'Exchanged', 'exchanged_iff', 'itinerary', 'Lap', 'exists_lap', 'Lap.occurrences_eq_visitCount',
            'Lap.onGamma_entry_iff', 'CurvePeriod', 'exists_curvePeriod', 'component_finite_of_finiteRotorSupport',
            'finiteOrigin_of_finiteRotorSupport', 'FiniteRotorSupport', 'finiteRotorSupport_lap', "lapIter_succ'", 'W_returnTime_symbols',
            'blankReplay_candidate_sound_general', 'blankReplaySymbols', 'dedupCells', 'tiling_apply', 'H1', 'one_lap_realisation',
            'criterionLists_iff', 'candidateCriterion_lists', 'replayFrom_closed', 'replayFrom_cont', 'replayFrom_mem',
            'replayFrom_missing_spec', 'replayFrom_closed_spec', 'replayFrom_exhausted_spec', 'replayFrom_stable',
            'replayFrom_closed_fuel_eq', 'replay_ext', 'replayFrom_ext', 'blankReplayMemDec', 'mem_dedupCells', 'blank', 'axisEdge',
            'BlankReplayState', 'blankReplay', 'CriterionLists', 'finitePorts_mono', 'gammaCell_iff', 'visitCount_le_two']
same_s = [n for n in REVIEWED if n in RB and n in PB and RB[n] == PB[n]]
same_a = [n for n in REVIEWED if n in KA and n in KP and KA[n] == KP[n]]
report(f'{len(same_s)}/{len(REVIEWED)} reviewed printed statements byte-identical to the prior evidence', len(same_s) == len(REVIEWED))
report(f'{len(same_a)}/{len(REVIEWED)} reviewed kernel-audit lines identical to the prior evidence', len(same_a) == len(REVIEWED))
# ---------------------------------------------------------------------------------------------------------------
print('(k) scope sentences')
rep = norm((root/'docs/m6_curve_tracing_report.md').read_text(encoding='utf-8'))
SC = ['M2 was continued within its recorded scope', 'No trajectory or concrete candidate was evaluated', 'no synthetic witness',
      'C2 has not been operationally applied', 'No companion or fossil was enumerated and Π was not constructed',
      'No physical one-lap realisation is claimed for arbitrary tables', 'U1 remains open',
      'the origin-curve part of U2 is now effective for finite symbol tables; its companion part remains open']
for s in SC:
    report(f'report scope sentence present: "{s}"', s in rep)
report('module-header scope sentences (TableLap: not claimed; TablePipeline: no companions, no Π; TableCandidateCurves: C2 not applied)',
       'which an arbitrary table need not satisfy; it is not claimed' in norm(mods['TableLap'])
       and 'It does not enumerate companions and does not construct Π.' in norm(mods['TablePipeline'])
       and 'companions are not enumerated, Π is not constructed, and C2 is not operationally applied' in norm(mods['TableCandidateCurves']))
# ---------------------------------------------------------------------------------------------------------------
print('(l) no evaluation, no placeholder, imports and declaration counts')
report('no #eval, example, sorry, admit, native_decide, unsafe or implemented_by in the six modules',
       not re.search(r'#eval|\bexample\b|\bsorry\b|\badmit\b|native_decide|\bunsafe\b|implemented_by', src))
report('no module imports TurmiteLean.Parity.All', not re.search(r'(?m)^import TurmiteLean\.Parity\.All\b', src))
report('no module opens Classical (operational definitions decide nothing classically)', 'open Classical' not in src)
imps = {m: re.findall(r'(?m)^import (\S+)', mods[m]) for m in modules}
report(f'imports in dependency order: {imps}',
       imps == {'SymbolTable': ['TurmiteLean.Parity.BlankReplayState', 'TurmiteLean.Parity.CurvePeriod'],
                'TableTrace': ['TurmiteLean.Parity.SymbolTable', 'TurmiteLean.Parity.ReplayTraversal'],
                'TableTraceCorrespondence': ['TurmiteLean.Parity.TableTrace'], 'TableLap': ['TurmiteLean.Parity.TableTraceCorrespondence'],
                'TablePipeline': ['TurmiteLean.Parity.TableLap'],
                'TableCandidateCurves': ['TurmiteLean.Parity.TablePipeline', 'TurmiteLean.Parity.BlankReplayObservation',
                                         'TurmiteLean.Parity.CriterionFinite']})
added = [n for n in RB if n not in PB]
report(f'added printed signatures: {len(added)} (expected 157)', len(added) == 157)
print(f'{npass} PASS, {nfail} FAIL')
sys.exit(0 if ok else 1)
