"""Correspondence checks of the m6-companion-tracing statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_companion_tracing_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives a
nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data.

Data: the printed statements docs/m6_companion_tracing_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_companion_tracing_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_curve_tracing_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks); the six new
modules TurmiteLean/Parity/{TableSites,TableComponentTrace,TableCompanionCollection,TableCompanions,TableFossils,
TableCandidateFossils}.lean; the reviewed TurmiteLean/Parity/PrefixOutputs.lean (the source of the reused otherEntry)
and TurmiteLean/Parity/ReplayTraversal.lean (the reused outcome type); and the report docs/m6_companion_tracing_report.md
(scope sentences only).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1`/`c.2` as `c.fst`/`c.snd`, `xu.1`/`xu.2` as
`xu.fst`/`xu.snd`, `x ∉ L` as `¬x ∈ L`, `∃ v ∈ X, P` as `∃ v, v ∈ X ∧ P`, and `⟨x, u⟩ : LatticeHalfEdge` as
`{ cell := x, side := u }`. A source block is the text of a declaration from its keyword line to the next blank line
(its docstring, which precedes the keyword line, is excluded). Two adaptations of the brief's forbidden-token list: the
semantic predicates are matched as the whole words `\\bExchanged\\b` and `\\bCompanionCell\\b`, so that the operational
names `tableExchanged` (the computed decision) and `tableCompanionCells` (the computed cell list) are not mistaken for
them.

The commission's audit list (item 7) and the brief's §6 step 13: (a) operational purity — source blocks, printed
signatures, exact kernel-audit lines; (b) other-arc orientation; (c) entry/exit conversion; (d) repeated components;
(e) exhausted receipts; (f) global coverage; (g) Π's two cell exclusions; (h) no chosen period or budget; (i) the
j/j+1 timestamps and the C2 plug; (j) the reviewed blocks byte-identical to the prior evidence's; (k) scope sentences
in the module headers and in the report; (l) no evaluation, no placeholder, imports and declaration counts."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('TableSites', 'TableComponentTrace', 'TableCompanionCollection', 'TableCompanions', 'TableFossils',
           'TableCandidateFossils')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
po = (root/'TurmiteLean/Parity/PrefixOutputs.lean').read_text(encoding='utf-8')
rt = (root/'TurmiteLean/Parity/ReplayTraversal.lean').read_text(encoding='utf-8')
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
EV = root/'docs/m6_companion_tracing_evidence'; PRIOR = root/'docs/m6_curve_tracing_evidence'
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
def body(name):
    """The defining text of an operational definition: after its first `:=`, or after its signature line for a definition
    by pattern matching (no `:=`)."""
    b = block(name, 'def')
    return b.split(':=', 1)[1] if ':=' in b else b.split('\n', 1)[1]
def proof(name):
    b = norm(block(name, 'theorem'))
    return b.split(':=', 1)[1] if ':=' in b else ''
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
FORB = re.compile(r'returnTime|lapIter|lapSymbols|visitedIter|visitCount|OnGamma|OnCompanion|GammaCell|\bCompanionCell\b|'
                  r'AttachedAt|\bExchanged\b|CurveConnected|\bLap\b|CurvePeriod|itinerary|Classical|choose|choice|noncomputable|'
                  r'StoredArcState|stageRecord|observeArcs|RealisesArcs|OracleCorrect|rotorLookup|exploration|observation|'
                  r'historyParity|Certificate|\bW\b|\bstep\b|\brun\b|blankReplayFirstExit|blankReplayInspected|budget|visited|'
                  r'parities|heading|dedupArcs|\bdedup\b|Fin sites')
ALLOW = {'SymbolTable', 'List', 'Cell', 'Nat', 'Side', 'LatticeHalfEdge', 'Tile', 'Bool', 'Visit', 'ReplayResult',
         'ReplayOutcome', 'StoredArc', 'TableSiteReceipt', 'TableCompanionOutcome', 'TableFossilOutcome', 'Prod'}
caps_of = lambda s: set(re.findall(r"(?<![\w.'])[A-Z][\w₀-₉']*", s))
# ---------------------------------------------------------------------------------------------------------------
print('(a) operational purity: source blocks, printed signatures, exact kernel-audit lines')
OPS = {'traceStates': PROP if False else FREE, 'tableSites': PROP, 'tableSiteReceipts': PROP, 'tableOutcomeClosed': FREE,
       'tableReceiptsClosed': FREE, 'tableCompanionArcs': FREE, 'tableCompanionCells': FREE, 'tableCompanions': PROP,
       'tablePiList': FREE, 'tableFossilPipeline': PROP}
for n, exp in OPS.items():
    b = block(n, 'def')
    report(f'{n}: source block ({len(b.splitlines())} lines) contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    sig = PS.get(n, '')
    report(f'{n}: printed signature mentions only the permitted types and no forbidden name: {sig}',
           sig != '' and caps_of(sig) <= ALLOW and not FORB.findall(sig) and not re.search(r'\bProp\b|Rotor|Fin\b|→ Nat →.*→ Nat', sig))
    report(f'{n}: kernel-audit line is exactly "{exp}" (actual: "{KA.get(n)}")', KA.get(n) == exp)
TYPES = [('structure', 'TableSiteReceipt'), ('inductive', 'TableCompanionOutcome'), ('inductive', 'TableFossilOutcome')]
for kw, n in TYPES:
    b = block(n, kw)
    report(f'{kw} {n}: source block contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    report(f'{kw} {n}: printed signature is "Type" and the kernel-audit line is "{FREE}"', PS.get(n) == 'Type' and KA.get(n) == FREE)
CTORS = {'TableSiteReceipt.mk': 'Cell × Side → ReplayResult → TableSiteReceipt',
         'TableCompanionOutcome.originIncomplete': 'ReplayResult → TableCompanionOutcome',
         'TableCompanionOutcome.incomplete': 'ReplayResult → List (Cell × Side) → List TableSiteReceipt → TableCompanionOutcome',
         'TableCompanionOutcome.complete': 'ReplayResult → List (Cell × Side) → List TableSiteReceipt → TableCompanionOutcome',
         'TableFossilOutcome.firstIncomplete': 'ReplayResult → TableFossilOutcome',
         'TableFossilOutcome.secondIncomplete': 'ReplayResult → SymbolTable → ReplayResult → TableFossilOutcome',
         'TableFossilOutcome.fossilsIncomplete': 'ReplayResult → SymbolTable → ReplayResult → List (Cell × Side) → List TableSiteReceipt → TableFossilOutcome',
         'TableFossilOutcome.complete': 'ReplayResult → SymbolTable → ReplayResult → List (Cell × Side) → List TableSiteReceipt → List Cell → TableFossilOutcome'}
report('every constructor of the three data types depends on no axioms: ' + str({c: KA.get(c) for c in CTORS}),
       all(KA.get(c) == FREE for c in CTORS))
fields = re.findall(r'(?m)^  (\w+) : (.*)$', block('TableSiteReceipt', 'structure'))
report(f'TableSiteReceipt fields are exactly the site and the trace result: {fields}',
       fields == [('site', 'Cell × Side'), ('result', 'ReplayResult')])
ctl_c = re.findall(r'(?m)^  \| (\w+)(.*)$', block('TableCompanionOutcome', 'inductive'))
ctl_f = re.findall(r'(?m)^  \| (\w+)(.*)$', block('TableFossilOutcome', 'inductive'))
report('the constructor fields of the two outcome types are ReplayResults, SymbolTables, site lists, receipt lists and a cell list only: '
       + str([c for c, _ in ctl_c] + [c for c, _ in ctl_f]),
       all(caps_of(rest) <= ALLOW for _, rest in ctl_c + ctl_f))
oe = block('otherEntry', 'def', po)
report(f'the reused otherEntry (reviewed, PrefixOutputs.lean) is the decided Side equality of the entry pair: {norm(oe)}',
       norm(oe) == 'def otherEntry (x : Cell) (s : Side) : Side := if s = (entryPair (oddColour x)).1 then '
       '(entryPair (oddColour x)).2 else (entryPair (oddColour x)).1' and not FORB.findall(oe))
report(f'otherEntry: printed signature "Cell → Side → Side" and kernel-audit line "{FREE}", identical to the prior evidence',
       PS.get('otherEntry') == 'Cell → Side → Side' and KA.get('otherEntry') == FREE and KP.get('otherEntry') == FREE
       and RB.get('otherEntry') == PB.get('otherEntry'))
readers = ['tableExchanged', 'tableTrace', 'tableOriginTrace', 'tablePipeline', 'tableSites', 'tableSiteReceipts']
props = [n for n, e in OPS.items() if e == PROP]
report('the propext of the operational layer enters only through the reviewed decoder readers: tableExchanged, tableTrace, '
       'tableOriginTrace and tablePipeline are each [propext] (the decoder tableSymbols), every [propext] new operational '
       'definition reads one of them or a new definition that does, and no axiom-free one reads any',
       all(KA.get(r) == PROP for r in ('tableExchanged', 'tableTrace', 'tableOriginTrace', 'tablePipeline', 'tableSymbols'))
       and all(any(re.search(r'\b' + r + r'\b', body(n)) for r in readers if r != n) for n in props)
       and all(not any(re.search(r'\b' + r + r'\b', body(n)) for r in readers)
               for n, e in OPS.items() if e == FREE))
print(f'   exceptions to "{FREE}": {len(props)} {props} — each [propext] only')
report('no list-membership decision in any operational definition (no `if h : _ ∈`, no `decide (_ ∈ _)`) and no module re-declares '
       'a membership instance', not any(re.search(r'if h\s*:\s*\S+ ∈|decide \(\S+ ∈', block(n, 'def')) for n in OPS)
       and 'blankReplayMemDec' not in src)
# ---------------------------------------------------------------------------------------------------------------
print('(b) other-arc orientation')
sb = norm(block('tableSites', 'def'))
report(f'tableSites applies otherEntry to the side of a RECORDED state (an element of traceStates r) and filters on the computed '
       f'count 1 and the computed exchange decision: {sb}',
       sb == 'def tableSites (F : SymbolTable) (r : ReplayResult) : List (Cell × Side) := ((traceStates r).filter (fun s => '
       'decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map (fun s => (s.cell, otherEntry s.cell s.side))')
report('traceStates is the recorded directed states of the result', norm(block('traceStates', 'def')).endswith(':= r.path.map Visit.state'))
report('tableSites_sound prints AttachedAt (tableSymbols F) x u for every listed site after a closed origin trace',
       PS.get('tableSites_sound') == '∀ (F : SymbolTable) (fuel : Nat), (tableOriginTrace F fuel).outcome = ReplayOutcome.closed → '
       '∀ (x : Cell) (u : Side), (x, u) ∈ tableSites F (tableOriginTrace F fuel) → AttachedAt (tableSymbols F) x u')
report('tableSites_entry prints isEntry of every listed representative, for ANY recorded result',
       PS.get('tableSites_entry') == '∀ (F : SymbolTable) (r : ReplayResult) (x : Cell) (u : Side), (x, u) ∈ tableSites F r → '
       'TruchetOrientation.isEntry { cell := x, side := u } = true')
report('tableSites_sound_entry prints the conjunction: an entry half-edge satisfying AttachedAt (tableSymbols F)',
       PS.get('tableSites_sound_entry', '').endswith('(x, u) ∈ tableSites F (tableOriginTrace F fuel) → '
       'TruchetOrientation.isEntry { cell := x, side := u } = true ∧ AttachedAt (tableSymbols F) x u'))
report('tableSites_complete prints both u\' = u and (tiling (tableSymbols F) x).mate u',
       PS.get('tableSites_complete', '').endswith('∀ (x : Cell) (u\' : Side), AttachedAt (tableSymbols F) x u\' → ∃ u, (x, u) ∈ '
       'tableSites F (tableOriginTrace F fuel) ∧ (u\' = u ∨ u\' = (tiling (tableSymbols F) x).mate u)'))
report('tableSites_cells_nodup prints (List.map Prod.fst (tableSites F r)).Nodup (one representative per attachment CELL)',
       PS.get('tableSites_cells_nodup') == '∀ (F : SymbolTable) (r : ReplayResult), (List.map Prod.fst (tableSites F r)).Nodup'
       and PS.get('tableSites_unique_cell', '').endswith('(x, u) ∈ tableSites F r → (x, u\') ∈ tableSites F r → u = u\''))
report('component independence: tableSites_component and tableSites_component_independent print the curve connectivity, '
       'tableSites_onCompanion_iff the characterisation of OnCompanion by the listed representatives',
       PS.get('tableSites_component', '').endswith('∃ u, (x, u) ∈ tableSites F (tableOriginTrace F fuel) ∧ (tiling (tableSymbols F)).'
       'CurveConnected { cell := x, side := u } { cell := x, side := u\' }')
       and PS.get('tableSites_component_independent', '').endswith('∀ (p : LatticeHalfEdge), (tiling (tableSymbols F)).CurveConnected '
       '{ cell := x, side := u } p ↔ (tiling (tableSymbols F)).CurveConnected { cell := x, side := u\' } p')
       and PS.get('tableSites_onCompanion_iff', '').endswith('∀ (p : LatticeHalfEdge), OnCompanion (tableSymbols F) p ↔ ∃ xu, xu ∈ '
       'tableSites F (tableOriginTrace F fuel) ∧ (tiling (tableSymbols F)).CurveConnected { cell := xu.fst, side := xu.snd } p'))
report('uniqueness is by attachment CELL, not by component: no printed statement claims that two sites are on different components',
       not any(re.search(r'¬\s*\(tiling \(tableSymbols F\)\)\.CurveConnected \{ cell := xu', PS.get(n, '')) for n in PS if n not in PB))
report('the soundness proof reads the recorded entry (tableOriginTrace_mem) and the reviewed single_entry_side / otherEntry_entry',
       all(t in proof('tableSites_sound') for t in ['tableOriginTrace_mem', 'single_entry_side', 'otherEntry_entry', 'tableExchanged_iff',
                                                    'tableOriginTrace_passCount']))
# ---------------------------------------------------------------------------------------------------------------
print('(c) entry/exit conversion')
report('tableTrace_closed_halfEdge prints ∨ v.state = (tiling (tableSymbols F)).internal q (an entry-based closed trace)',
       PS.get('tableTrace_closed_halfEdge') == '∀ (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat), TruchetOrientation.isEntry e₀ = '
       'true → (tableTrace F e₀ fuel).outcome = ReplayOutcome.closed → ∀ (q : LatticeHalfEdge), (tiling (tableSymbols F)).CurveConnected '
       'e₀ q ↔ ∃ v, v ∈ (tableTrace F e₀ fuel).path ∧ (v.state = q ∨ v.state = (tiling (tableSymbols F)).internal q)')
report('tableCompanionHalfEdge_iff prints the same conversion for the companions, under closure of every receipt',
       PS.get('tableCompanionHalfEdge_iff', '').endswith('∀ (p : LatticeHalfEdge), OnCompanion (tableSymbols F) p ↔ ∃ rc, rc ∈ '
       'tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel ∧ ∃ v, v ∈ rc.result.path ∧ (v.state = p ∨ v.state = '
       '(tiling (tableSymbols F)).internal p)')
       and 'tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true →' in PS.get('tableCompanionHalfEdge_iff', ''))
report('tableTrace_closed_mem: the visits are exactly the ENTRY half-edges of the component with their frozen tiles',
       PS.get('tableTrace_closed_mem', '').endswith('∀ (v : Visit), v ∈ (tableTrace F e₀ fuel).path ↔ TruchetOrientation.isEntry '
       'v.state = true ∧ (tiling (tableSymbols F)).CurveConnected e₀ v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell'))
report('the exact captured arcs and cells of the component, and the period derived INSIDE the proofs (tableTrace_period_of_closed)',
       PS.get('tableTrace_closed_arcs', '').endswith('∀ (a : StoredArc), a ∈ traceArcs (tableTrace F e₀ fuel) ↔ arcsOf (tiling '
       '(tableSymbols F)) ((tiling (tableSymbols F)).CurveConnected e₀) a')
       and PS.get('tableTrace_closed_cells', '').endswith('∀ (x : Cell), x ∈ traceCells (tableTrace F e₀ fuel) ↔ ∃ s, (tiling '
       '(tableSymbols F)).CurveConnected e₀ { cell := x, side := s }')
       and 'tableTrace_period_of_closed' in proof('tableTrace_closed_mem') and 'tableTrace_period_of_closed' in proof('tableTrace_closed_nodup'))
report('soundness without closure for ANY trace (tableTrace_mem_connected has no closure hypothesis)',
       PS.get('tableTrace_mem_connected') == '∀ (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit), v ∈ (tableTrace F e₀ '
       'fuel).path → (tiling (tableSymbols F)).CurveConnected e₀ v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell')
report('the companion tracer is the reviewed tableTrace over the TOTAL decoder (no cover or visited-set confinement)',
       norm(block('tableSiteReceipts', 'def')).endswith(':= sites.map (fun s => ⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩)')
       and not re.search(r'cover|visited|∈', block('tableSiteReceipts', 'def')))
# ---------------------------------------------------------------------------------------------------------------
print('(d) repeated components')
ab = norm(block('tableCompanionArcs', 'def')); cb = norm(block('tableCompanionCells', 'def'))
report(f'tableCompanionArcs is a flatMap of the receipts\' captured arcs with NO deduplication: {ab}',
       ab.endswith(':= rs.flatMap (fun rc => traceArcs rc.result)') and 'dedup' not in ab)
report(f'tableCompanionCells deduplicates CELLS only: {cb}', cb.endswith(':= dedupCells (rs.flatMap (fun rc => traceCells rc.result))'))
report('tableSiteReceipts_sites prints = sites (provenance and alignment), tableSiteReceipts_mem_spec the provenance of each receipt',
       PS.get('tableSiteReceipts_sites') == '∀ (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat), List.map TableSiteReceipt.site '
       '(tableSiteReceipts F sites fuel) = sites'
       and PS.get('tableSiteReceipts_mem_spec', '').endswith('rc ∈ tableSiteReceipts F sites fuel → rc.site ∈ sites ∧ rc.result = '
       'tableTrace F { cell := rc.site.fst, side := rc.site.snd } fuel'))
report('tableSiteReceipts_same_component present: two closed receipts on one component record the same arc set (a repetition)',
       PS.get('tableSiteReceipts_same_component', '').endswith('(tiling (tableSymbols F)).CurveConnected { cell := rc.site.fst, side := '
       'rc.site.snd } { cell := rc\'.site.fst, side := rc\'.site.snd } → ∀ (a : StoredArc), a ∈ traceArcs rc.result ↔ a ∈ traceArcs rc\'.result'))
report('NO printed statement claims that the arc collection is duplicate-free',
       not any(re.search(r'\(tableCompanionArcs [^)]*\)\.Nodup|List\.Nodup \(tableCompanionArcs', PS.get(n, '')) for n in PS))
report('the cell deduplication discards no arc: every collected arc\'s cell is collected and every collected cell carries a collected arc',
       PS.get('tableCompanionArcs_cell_mem', '').endswith('a ∈ tableCompanionArcs rs → a.cell ∈ tableCompanionCells rs')
       and PS.get('tableCompanionCells_arc_mem', '').endswith('x ∈ tableCompanionCells rs → ∃ a, a ∈ tableCompanionArcs rs ∧ a.cell = x'))
# ---------------------------------------------------------------------------------------------------------------
print('(e) exhausted receipts')
cic = [c for c, _ in ctl_c]; cif = [c for c, _ in ctl_f]
report(f'TableCompanionOutcome has exactly three constructors: {cic}', cic == ['originIncomplete', 'incomplete', 'complete'])
report(f'TableFossilOutcome has exactly four constructors: {cif}', cif == ['firstIncomplete', 'secondIncomplete', 'fossilsIncomplete', 'complete'])
CTOR_SRC = {'originIncomplete': '(trace : ReplayResult)',
            'incomplete': '(trace : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)',
            'complete': '(trace : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)'}
CTOR_SRC_F = {'firstIncomplete': '(trace₁ : ReplayResult)',
              'secondIncomplete': '(trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)',
              'fossilsIncomplete': '(trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult) (sites : List (Cell × Side)) '
                                   '(receipts : List TableSiteReceipt)',
              'complete': '(trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult) (sites : List (Cell × Side)) '
                          '(receipts : List TableSiteReceipt) (pi : List Cell)'}
def ctor_fields(name):
    b = block(name, 'inductive')
    lines = [l for l in b.splitlines() if not l.strip().startswith(('/-', '-/')) ]
    out = {}; cur = None
    for l in b.splitlines():
        m = re.match(r'^  \| (\w+)(.*)$', l)
        if m: cur = m.group(1); out[cur] = m.group(2).strip()
        elif cur and l.startswith('      ') and not l.strip().startswith(('/--', '-/')) and '-/' not in l: out[cur] += ' ' + l.strip()
    return {k: norm(v) for k, v in out.items()}
fc = ctor_fields('TableCompanionOutcome'); ff = ctor_fields('TableFossilOutcome')
report(f'the incomplete and fossilsIncomplete constructors carry the sites AND the receipts (constructor fields from the sources: {fc}, {ff})',
       fc == CTOR_SRC and ff == CTOR_SRC_F)
tc = norm(block('tableCompanions', 'def')); tf = norm(block('tableFossilPipeline', 'def'))
report(f'tableCompanions: only a closed origin trace generates sites; the complete arm is guarded by tableReceiptsClosed (match … with '
       f'| true =>); every other arm keeps its evidence: {tc}',
       tc == 'def tableCompanions (F : SymbolTable) (fuel : Nat) : TableCompanionOutcome := match (tableOriginTrace F fuel).outcome with '
       '| .closed => match tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with | true => .complete '
       '(tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel)) (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) '
       '| false => .incomplete (tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel)) (tableSiteReceipts F (tableSites F '
       '(tableOriginTrace F fuel)) fuel) | .exhausted _ => .originIncomplete (tableOriginTrace F fuel) | .missing _ => .originIncomplete '
       '(tableOriginTrace F fuel)')
report(f'tableFossilPipeline: the reviewed pipeline\'s failures propagated; the complete arm guarded by tableReceiptsClosed: {tf}',
       tf == 'def tableFossilPipeline (F : SymbolTable) (fuel : Nat) : TableFossilOutcome := match tablePipeline F fuel with | '
       '.firstIncomplete r₁ => .firstIncomplete r₁ | .secondIncomplete r₁ F₁ r₂ => .secondIncomplete r₁ F₁ r₂ | .complete r₁ F₁ r₂ => '
       'match tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) with | true => .complete r₁ F₁ r₂ (tableSites F₁ r₂) '
       '(tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) (tablePiList r₁ r₂ (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)) | false => '
       '.fossilsIncomplete r₁ F₁ r₂ (tableSites F₁ r₂) (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)')
report('the closure test is the Boolean all over the recorded outcomes, and the empty list passes it',
       norm(block('tableReceiptsClosed', 'def')).endswith(':= rs.all (fun rc => tableOutcomeClosed rc.result.outcome)')
       and norm(block('tableOutcomeClosed', 'def')) == 'def tableOutcomeClosed : ReplayOutcome → Bool | .closed => true | .exhausted _ => false | .missing _ => false'
       and PS.get('tableReceiptsClosed_nil') == 'tableReceiptsClosed [] = true')
for n, field in [('tableCompanions_incomplete_spec', 'OnCompanion (tableSymbols F) v.state'),
                 ('tableFossilPipeline_fossilsIncomplete_spec', 'OnCompanion (lapSymbols (tableSymbols F)) v.state')]:
    s = PS.get(n, '')
    report(f'{n} prints ReplayOutcome.exhausted, .length = fuel and {field} (sound, uncertified retained evidence)',
           '(∃ rc, rc ∈ rs ∧ ∃ e, rc.result.outcome = ReplayOutcome.exhausted e ∧ rc.result.path.length = fuel)' in s and field in s
           and 'rs = tableSiteReceipts' in s)
report('an exhausted receipt retains its exact partial path (tableSiteReceipts_exhausted_spec), and a failed test exhibits it',
       '.path.reverse = List.map (fun k => tableVisit F ((tiling (tableSymbols F)).curveGraph.power k { cell := rc.site.fst, side := rc.site.snd })) (List.range fuel)'
       in PS.get('tableSiteReceipts_exhausted_spec', '')
       and PS.get('tableReceiptsClosed_exists_open') == '∀ (rs : List TableSiteReceipt), tableReceiptsClosed rs = false → ∃ rc, rc ∈ rs ∧ '
       'rc.result.outcome ≠ ReplayOutcome.closed')
report('an incomplete origin trace generates no site and retains its partial path (tableCompanions_originIncomplete_spec)',
       'ReplayOutcome.exhausted e' in PS.get('tableCompanions_originIncomplete_spec', '')
       and '(List.range fuel)' in PS.get('tableCompanions_originIncomplete_spec', '')
       and PS.get('tableCompanions_of_sites_nil', '').endswith('tableSites F (tableOriginTrace F fuel) = [] → tableCompanions F fuel = '
       'TableCompanionOutcome.complete (tableOriginTrace F fuel) [] [] ∧ ∀ (p : LatticeHalfEdge), ¬OnCompanion (tableSymbols F) p'))
report('the two reviewed failure branches are propagated with their evidence (first/secondIncomplete specs)',
       PS.get('tableFossilPipeline_firstIncomplete_spec', '').count('ReplayOutcome.exhausted e') == 1
       and 'tablePipeline F fuel = TablePipelineOutcome.firstIncomplete r₁' in PS.get('tableFossilPipeline_firstIncomplete_spec', '')
       and 'tablePipeline F fuel = TablePipelineOutcome.secondIncomplete r₁ F₁ r₂' in PS.get('tableFossilPipeline_secondIncomplete_spec', '')
       and 'r₂.outcome = ReplayOutcome.exhausted e' in PS.get('tableFossilPipeline_secondIncomplete_spec', ''))
# ---------------------------------------------------------------------------------------------------------------
print('(f) global coverage')
hyp_all = 'tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true →'
report('tableCompanionArcs_iff prints ↔ arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a, under the closure test',
       PS.get('tableCompanionArcs_iff', '').endswith('↔ arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a')
       and hyp_all in PS.get('tableCompanionArcs_iff', ''))
report('tableCompanionCells_iff prints ↔ CompanionCell (tableSymbols F) x, under the closure test',
       PS.get('tableCompanionCells_iff', '').endswith('↔ CompanionCell (tableSymbols F) x') and hyp_all in PS.get('tableCompanionCells_iff', ''))
report('soundness needs no closure (tableCompanionArcs_sound, tableCompanionCells_sound, tableSiteReceipts_sound have no closure test)',
       all('tableReceiptsClosed' not in PS.get(n, 'tableReceiptsClosed') for n in
           ['tableCompanionArcs_sound', 'tableCompanionCells_sound', 'tableSiteReceipts_sound']))
report('every semantic attachment site is represented (tableSites_complete present) and the complete spec carries both directions',
       'tableSites_complete' in PS and '(∀ (a : StoredArc), a ∈ tableCompanionArcs rs ↔ arcsOf (tiling (tableSymbols F)) (OnCompanion '
       '(tableSymbols F)) a) ∧ ∀ (x : Cell), x ∈ tableCompanionCells rs ↔ CompanionCell (tableSymbols F) x' in PS.get('tableCompanions_complete_spec', ''))
# ---------------------------------------------------------------------------------------------------------------
print('(g) Π\'s two cell exclusions')
pb = norm(block('tablePiList', 'def'))
report(f'tablePiList removes the cells of BOTH captured origin curves by the computed pass counts and reads no cover, visited set or '
       f'membership: {pb}',
       pb == 'def tablePiList (r₁ r₂ : ReplayResult) (rs : List TableSiteReceipt) : List Cell := (tableCompanionCells rs).filter '
       '(fun x => decide (tracePassCount r₁ x = 0) && decide (tracePassCount r₂ x = 0))'
       and 'tracePassCount r₁ x = 0' in pb and 'tracePassCount r₂ x = 0' in pb and not re.search(r'cover|visited|∈', pb))
report('tableFossilPipeline_piDom prints ∀ (V : Cell → Bool) (x : Cell), x ∈ pi ↔ (stageRecord (tableSymbols F) V).erase.PiDom x',
       PS.get('tableFossilPipeline_piDom', '').endswith('→ ∀ (V : Cell → Bool) (x : Cell), x ∈ pi ↔ (stageRecord (tableSymbols F) V).erase.PiDom x'))
report('tableFossilPipeline_pi_nodup present (pi.Nodup) and mem_tablePiList prints the two exclusions',
       PS.get('tableFossilPipeline_pi_nodup', '').endswith('pi.Nodup')
       and PS.get('mem_tablePiList', '').endswith('x ∈ tablePiList r₁ r₂ rs ↔ x ∈ tableCompanionCells rs ∧ tracePassCount r₁ x = 0 ∧ '
       'tracePassCount r₂ x = 0'))
report('the Π proof derives the arc and cell identifications through the reviewed definitions',
       all(t in proof('tablePiList_piDom') for t in ['arcCells_arcsOf', 'onCompanion_mateClosed', 'onGamma_mateClosed', 'originCell_iff',
                                                    'passCount'])
       and 'arcHalfEdges_arcsOf' in proof('arcCells_arcsOf'))
report('the timestamps of the fossil pipeline: r₁ for σ, r₂ and the fossils for lapSymbols σ, the stored parity σ\'s',
       'DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧ DescribesOrigin (lapSymbols (tableSymbols F)) r₂'
       in PS.get('tableFossilPipeline_complete_spec', '')
       and PS.get('tableFossilPipeline_fossilArcs', '').endswith('a ∈ tableCompanionArcs rs ↔ arcsOf (tiling (lapSymbols (tableSymbols F))) '
       '(OnCompanion (lapSymbols (tableSymbols F))) a')
       and PS.get('tableFossilPipeline_pi_parity', '').endswith('∀ (V : Cell → Bool) (x : Cell), x ∈ pi → ∃ hx\', '
       '(stageRecord (tableSymbols F) V).π ⟨x, hx\'⟩ = parity (tableSymbols F x)')
       and '∃ hx\' : (stageRecord (tableSymbols F) V).erase.PiDom x,' in norm(block('tableFossilPipeline_pi_parity', 'theorem')))
report('the record\'s arc fields arcs0, arcs1, arcsFos are the captured collections; arcsAtt is not claimed',
       all(f in PS.get('tableFossilPipeline_record_arcs', '') for f in ['.arcs0 a ↔ a ∈ traceArcs r₁', '.arcs1 a ↔ a ∈ traceArcs r₂',
                                                                       '.arcsFos a ↔ a ∈ tableCompanionArcs rs'])
       and not any('arcsAtt' in PS.get(n, '') for n in PS if n not in PB))
# ---------------------------------------------------------------------------------------------------------------
print('(h) no chosen period or budget')
for n, k in [('tableSites', 0), ('tableSiteReceipts', 1), ('tableCompanions', 1), ('tableFossilPipeline', 1), ('tablePiList', 0)]:
    s = PS.get(n, '')
    report(f'{n}: exactly {k} Nat argument(s) (the public fuel) and no Lap/CurvePeriod/Fin/index argument: {s}',
           len(re.findall(r'\bNat\b', s)) == k and not re.search(r'\bLap\b|CurvePeriod|\bFin\b|returnTime|lapIter', s))
for n in ['tableCompanions_exists_fuel', 'tableFossilPipeline_exists_fuel', 'candidate_fossils_exists_fuel']:
    report(f'{n} prints ∃ N, ∀ (fuel : Nat), N ≤ fuel →', '∃ N, ∀ (fuel : Nat), N ≤ fuel →' in PS.get(n, ''))
report('the periods are derived INSIDE the proofs: tableSitePeriods_bound from exists_curvePeriod and the representation\'s finite '
       'components; the companion bound over the site list of the STABLE origin trace; the fossil bound over the site list of the '
       'STABLE complete pipeline',
       all(t in proof('tableSitePeriods_bound') for t in ['exists_curvePeriod', 'tableSymbols_componentFinite'])
       and all(t in proof('tableCompanions_exists_fuel') for t in ['exists_lap', 'tableOriginTrace_stable', 'tableSitePeriods_bound',
                                                                  'tableSiteReceipts_closed_of_bound'])
       and all(t in proof('tableFossilPipeline_exists_fuel') for t in ['tablePipeline_exists_fuel', 'tablePipeline_stable',
                                                                      'tableSitePeriods_bound', 'tableSiteReceipts_closed_of_bound']))
report('the fuel convention: in both constructions every trace uses the ONE public fuel verbatim',
       tc.count('fuel') == 14 and tc.count('tableOriginTrace F fuel') == 10 and tc.count(') fuel)') == 3
       and set(re.findall(r'tableOriginTrace F (\w+)', tc)) == {'fuel'}
       and set(re.findall(r'tableSiteReceipts F \(tableSites F \(tableOriginTrace F fuel\)\) (\w+)', tc)) == {'fuel'}
       and tf.count('fuel') == 6 and 'tablePipeline F fuel' in tf and tf.count('(tableSites F₁ r₂) fuel') == 4
       and set(re.findall(r'\(tableSites F₁ r₂\) (\w+)', tf)) == {'fuel'})
report('no per-site budget vector anywhere in the six modules', not re.search(r'Fin\s*\(?\s*\w*sites?\.length|Fin sites', src))
# ---------------------------------------------------------------------------------------------------------------
print('(i) the j/j+1 timestamps and the C2 plug')
cf = PS.get('candidate_fossils', '')
hyp, _, concl = cf.partition('∃ j,')
report('candidate_fossils: the hypotheses contain no returnTime, lapIter or index (j is bound by ∃ j in the conclusion)',
       hyp != '' and not re.search(r'returnTime|lapIter|\bj\b', hyp) and 'tableFossilPipeline (tableOfSnapshot c.snd) fuel' in hyp)
report('candidate_fossils prints Γ_j, the stage j+1 table, Γ_{j+1}, the two count-one domains, the fossil arcs at j+1 and as '
       '(observeArcs blank j).arcsFos, the fossil cells at j+1, the exact Π presentation, pi.Nodup and the visited presentation',
       concl.strip() == 'j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧ DescribesOrigin (lapIter j blank) r₁ ∧ tableSymbols F₁ = lapIter (j + 1) '
       'blank ∧ DescribesOrigin (lapIter (j + 1) blank) r₂ ∧ (∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧ '
       '(∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) ∧ (∀ (a : StoredArc), a ∈ tableCompanionArcs rs ↔ '
       'arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) a) ∧ (∀ (a : StoredArc), a ∈ tableCompanionArcs rs ↔ '
       '(observeArcs blank j).arcsFos a) ∧ (∀ (x : Cell), x ∈ tableCompanionCells rs ↔ CompanionCell (lapIter (j + 1) blank) x) ∧ '
       '(∀ (x : Cell), (observeArcs blank j).erase.PiDom x ↔ x ∈ pi) ∧ pi.Nodup ∧ ∀ (x : Cell), visitedIter j blank emptyVisited x = true ↔ x ∈ D₀')
report('candidate_fossils derives j by the reviewed soundness theorem and the timestamps by the reviewed bridges and lapIter_succ\'',
       all(t in proof('candidate_fossils') for t in ['blankReplay_candidate_sound_general', 'W_returnTime_symbols', 'W_returnTime_visited',
                                                    'observeArcs_eq_stageRecord', "lapIter_succ'", 'tableOfSnapshot_symbols',
                                                    'tableFossilPipeline_complete_spec']))
cw = PS.get('candidate_fossils_walker', '')
report('candidate_fossils_walker: the timestamps T_j and T_{j+1} against the actual walker states, visited set at T_j',
       'DescribesOrigin (W blank (returnTime blank ⋯ j)).symbols r₁ ∧ tableSymbols F₁ = (W blank (returnTime blank ⋯ (j + 1))).symbols ∧ '
       'DescribesOrigin (W blank (returnTime blank ⋯ (j + 1))).symbols r₂' in cw
       and 'arcsOf (tiling (W blank (returnTime blank ⋯ (j + 1))).symbols) (OnCompanion (W blank (returnTime blank ⋯ (j + 1))).symbols) a' in cw
       and cw.endswith('∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ D₀'))
ccr = PS.get('candidate_fossils_criterion', '')
report('candidate_fossils_criterion prints CriterionLists R o j D₀ (traceCountOne r₁) (traceCountOne r₂) pi; RealisesArcs, '
       'RotorOracleCorrect and the visitedIter equality occur as hypotheses only; NO L/LPi list hypothesis',
       'RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →' in ccr
       and ccr.endswith('(RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ↔ CriterionLists R o j D₀ (traceCountOne r₁) (traceCountOne r₂) pi)')
       and not re.search(r'\(L LPi|\bLPi\b|\(L : List Cell\)|∀ \(L', ccr)
       and 'candidateCriterion_lists' in proof('candidate_fossils_criterion'))
report('the visited presentation L := D₀ is DERIVED in the proof from the replay-soundness conjunct (via candidate_fossils and hV)',
       re.search(r'rw \[← hV\]', proof('candidate_fossils_criterion')) is not None and 'hvis' in proof('candidate_fossils_criterion'))
ccl = PS.get('candidate_fossils_criterion_lists', '')
report('candidate_fossils_criterion_lists: the reviewed shape with only the Π list replaced (arbitrary L with its hypothesis)',
       '∀ (L : List Cell), (∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L) →' in ccl
       and ccl.endswith('CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) pi)') and 'LPi' not in ccl)
report('no new query or record-reading type: no new declaration mentions Query/Transcript, no operational definition reads a '
       'stored-record field', not [n for n in PS if n not in PB and re.search(r'Query|Transcript|transcript', n)]
       and not re.search(r'Query|transcript', src)
       and not any(re.search(r'StoredArcState|\.F0|\.F1|rotorLookup|\.arcs0|\.arcsFos', block(n, 'def')) for n in OPS))
report('CriterionLists stays a proposition: no new Bool-valued C2 test (no new declaration whose printed type ends in Bool mentions '
       'CriterionLists, R or an oracle)', not any(re.search(r'CriterionLists|StoredArcState', PS.get(n, '')) and PS.get(n, '').endswith('Bool')
                                               for n in PS if n not in PB))
# ---------------------------------------------------------------------------------------------------------------
print('(j) reviewed blocks byte-identical to the prior evidence')
REVIEWED = ['AttachedAt', 'OnCompanion', 'GammaCell', 'CompanionCell', 'site_sides', 'companion_site_once', 'otherEntry', 'otherEntry_entry',
            'otherEntry_pair', 'entryPair', 'arcEntry', 'arcEntry_mem', 'arcEntry_entry', 'entry_iff_pair', 'visitCount_one_iff', 'exchanged_iff',
            'originCell_iff', 'CurvePeriod', 'CurvePeriod.entry_iff', 'CurvePeriod.halfEdge_covered', 'exists_curvePeriod',
            'component_finite_of_finiteRotorSupport', 'arcsOf', 'arcHalfEdges', 'MateClosed', 'arcHalfEdges_arcsOf', 'onCompanion_mateClosed',
            'onGamma_mateClosed', 'ArcCells', 'ObsPi', 'ObservableState.PiDom', 'StoredArcState.erase', 'stageRecord', 'observeArcs',
            'observeArcs_eq_stageRecord', 'stageRecord_piDom', 'piDom_companionCell_succ', 'exists_piDom_list', 'CriterionLists',
            'criterionLists_iff', 'candidateCriterion_lists', 'blankReplay_candidate_sound_general', 'W_returnTime_symbols',
            'W_returnTime_visited', "lapIter_succ'", 'tableSymbols', 'tableTrace', 'tableOriginTrace', 'tableExchanged', 'tableLapTable',
            'tablePipeline', 'tablePipeline_complete_spec', 'tracePassCount', 'traceCells', 'traceCountOne', 'traceArcs', 'DescribesOrigin',
            'candidate_curves', 'candidate_curves_criterion', 'single_entry_side', 'tableTrace_period_of_closed', 'tableTrace_path_of_period',
            'tableTrace_closed_first_return', 'tableOriginTrace_mem', 'tableOriginTrace_passCount', 'tableExchanged_iff', 'dedupCells',
            'replayFrom', 'ReplayOutcome', 'ReplayResult', 'Visit', 'Visit.arc', 'tableSymbols_componentFinite']
same_s = [n for n in REVIEWED if n in RB and n in PB and RB[n] == PB[n]]
same_a = [n for n in REVIEWED if n in KA and n in KP and KA[n] == KP[n]]
report(f'{len(same_s)}/{len(REVIEWED)} reviewed printed statements byte-identical to the prior evidence', len(same_s) == len(REVIEWED))
report(f'{len(same_a)}/{len(REVIEWED)} reviewed kernel-audit lines identical to the prior evidence', len(same_a) == len(REVIEWED))
report('the reused replay outcome type is unchanged (three constructors closed / exhausted / missing)',
       re.findall(r'(?m)^  \| (\w+)', block('ReplayOutcome', 'inductive', rt)) == ['closed', 'exhausted', 'missing'])
# ---------------------------------------------------------------------------------------------------------------
print('(k) scope sentences')
SCOPE_H = ('The adopted M2 construction is continued within its recorded scope; everything is defined and proved symbolically: no '
           'trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction or validation rerun is involved.')
report('every module header carries the scope sentence (M2 continued within its recorded scope; no trajectory or candidate '
       'evaluated; no synthetic witness, Golly run, extraction or validation rerun)', all(SCOPE_H in norm(mods[m]) for m in modules))
report('module-header scope sentences: TableCompanions (frozen geometry; physical lap realisation not claimed: one_lap_realisation '
       'needs FiniteOrigin and H1), TableFossils (arcsAtt not claimed; no parity recovered), TableCandidateFossils (C2 not applied, '
       'CriterionLists a proposition; the stop list)',
       'which an arbitrary table need not satisfy; it is not claimed here' in norm(mods['TableCompanions'])
       and '`one_lap_realisation` needs `FiniteOrigin σ` and `H1 σ`' in norm(mods['TableCompanions'])
       and 'the field arcsAtt (the companions of σ itself) is NOT traced here and is not claimed' in norm(mods['TableFossils'])
       and 'no parity is recovered or computed' in norm(mods['TableFossils'])
       and 'C2 is not operationally applied: `CriterionLists` stays a proposition and nothing decides it' in norm(mods['TableCandidateFossils'])
       and ('Not done here: operational C2 filtering, procedure P, achievement (c), any claim about Λ\'s cardinality, parity recovery, '
            'empirical execution, residual elimination, Addendum 4.') in norm(mods['TableCandidateFossils']))
rep_path = root/'docs/m6_companion_tracing_report.md'
rep = norm(rep_path.read_text(encoding='utf-8')) if rep_path.exists() else ''
SC = ['M2 was continued within its recorded scope', 'No trajectory or concrete candidate was evaluated',
      'no synthetic witness, Golly run, extraction or validation rerun',
      'C2 has not been operationally applied: `CriterionLists` is a proposition and nothing decides it',
      'No procedure P, no achievement (c), no claim about Λ\'s cardinality and no parity recovery',
      'No physical one-lap realisation is claimed for arbitrary tables',
      'The `arcsAtt` field (the companions of σ itself) is not traced and not claimed',
      'no companion of σ itself is enumerated beyond the fossils needed for Π',
      'Nothing is decided classically in any operational definition', 'U1 remains open',
      'U2 is now effective for finite symbol tables']
for s in SC:
    report(f'report scope sentence present: "{s}"', s in rep)
# ---------------------------------------------------------------------------------------------------------------
print('(l) no evaluation, no placeholder, imports and declaration counts')
report('no #eval, example, sorry, admit, native_decide, unsafe or implemented_by in the six modules',
       not re.search(r'#eval|\bexample\b|\bsorry\b|\badmit\b|native_decide|\bunsafe\b|implemented_by', src))
report('no module imports TurmiteLean.Parity.All', not re.search(r'(?m)^import TurmiteLean\.Parity\.All\b', src))
report('no module opens Classical (operational definitions decide nothing classically)', 'open Classical' not in src)
report('no decide/rfl evaluation of a trace, site list or pipeline at a concrete table, list or time',
       not re.search(r'decide\s*\(\s*tableTrace|tableSites \(⟨|tableCompanions \(⟨|tableFossilPipeline \(⟨|blankReplay \[', src))
imps = {m: re.findall(r'(?m)^import (\S+)', mods[m]) for m in modules}
report(f'imports in dependency order: {imps}',
       imps == {'TableSites': ['TurmiteLean.Parity.TableLap', 'TurmiteLean.Parity.PrefixOutputs', 'TurmiteLean.Parity.Companions',
                               'TurmiteLean.Parity.Anchors'],
                'TableComponentTrace': ['TurmiteLean.Parity.TableTraceCorrespondence'],
                'TableCompanionCollection': ['TurmiteLean.Parity.TableSites', 'TurmiteLean.Parity.TableComponentTrace'],
                'TableCompanions': ['TurmiteLean.Parity.TableCompanionCollection'],
                'TableFossils': ['TurmiteLean.Parity.TableCompanions', 'TurmiteLean.Parity.TablePipeline', 'TurmiteLean.Parity.StageRecord'],
                'TableCandidateFossils': ['TurmiteLean.Parity.TableFossils', 'TurmiteLean.Parity.TableCandidateCurves']})
added = [n for n in RB if n not in PB]
report(f'added printed signatures: {len(added)} (expected 132)', len(added) == 132)
report('the oracle-driven layer\'s definitions are not reused (no SiteReceipt, foldSites, siteListOf, sitesOf, canonicalSites, '
       'replayStates, completedArcs, allArcs, dedupArcs, AllClosed, SitesSound, SitesComplete in the six modules)',
       not re.search(r'\b(SiteReceipt|foldSites|siteListOf|sitesOf|canonicalSites|replayStates|completedArcs|allArcs|dedupArcs|AllClosed|'
                     r'SitesSound|SitesComplete|replayCells|visitOf)\b', src))
print(f'{npass} PASS, {nfail} FAIL')
sys.exit(0 if ok else 1)
