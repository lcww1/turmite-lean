"""Correspondence checks of the m6-c2-comparison statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_c2_comparison_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives a
nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data. With CORRESPONDENCE_DRYRUN=1 (scratch dry
runs only) an absent report is reported as pending instead of failing.

Data: the printed statements docs/m6_c2_comparison_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_c2_comparison_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_companion_tracing_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks); the four
new modules TurmiteLean/Parity/{C2Reads,C2Core,C2Compare,C2Correctness}.lean; and docs/m6_c2_comparison_report.md
(scope sentences, the evaluation policy and the counting convention only).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1`/`c.2` as `c.fst`/`c.snd`, `p.1`/`p.2` as `p.fst`/`p.snd`,
`∀ x ∈ L, P` as `∀ (x : Cell), x ∈ L → P`, `∃ h : P, Q` as `∃ h, Q`, `C2Outcome.IsAccepted out` as `out.IsAccepted`
and `C2Read.AgreesWith I e` as written. A source block is the text of a declaration from its keyword line to the next
blank line (its docstring, which precedes the keyword line, is excluded; docstrings of constructors and fields inside
the block are included). The semantic predicate `Exchanged` is matched as the whole word `\\bExchanged\\b`, so that the
computed decision `tableExchanged` is not mistaken for it; `noncomputable` is allowed only as the declaration keyword of
c2ReadsOf, c2Compare and c2Observe (the M1 boundary and its two users).

The commission's audit list (item 7: "the guarded π clause, original-versus-lap timestamps, incomplete-versus-rejected
outcomes, captured rotor reuse, executed stored-read accounting and both directions of compatibility") and the brief's
§6 step 13: (a) operational purity and the M1 boundary; (b) the guarded π clause; (c) original-versus-lap timestamps;
(d) incomplete versus rejected; (e) captured rotor reuse; (f) executed stored-read accounting; (g) both directions of
compatibility; (h) no operational input; (i) the determinism chain; (j) the reviewed blocks byte-identical to the
prior evidence's; (k) scope sentences in the module headers and in the report; (l) no evaluation, no placeholder,
imports and declaration counts."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
modules = ('C2Reads', 'C2Core', 'C2Compare', 'C2Correctness')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
strip = lambda t: t.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
def uncomment(t):
    t = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), t, flags=re.S)
    return re.sub(r'--[^\n]*', '', t)
code = uncomment(src)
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
EV = root/'docs/m6_c2_comparison_evidence'; PRIOR = root/'docs/m6_companion_tracing_evidence'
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
def block(name, text=None):
    text = src if text is None else text
    m = re.search(r"(?m)^(?:noncomputable )?(?:def|structure|inductive|theorem) " + re.escape(name) + r"(?=[\s(\[{:])", text)
    assert m, name
    rest = text[m.start():]
    e = re.search(r'\n\n', rest)
    return rest[:e.start()] if e else rest
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
CLASSICAL = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
FORB = re.compile(r'returnTime|lapIter|lapSymbols|visitedIter|visitCount|OnGamma|OnCompanion|GammaCell|CompanionCell|AttachedAt|'
                  r'\bExchanged\b|CurveConnected|\bLap\b|CurvePeriod|itinerary|stageRecord|observeArcs|RealisesArcs|OracleCorrect|'
                  r'CriterionLists|blankLabelSet|historyParity|rotorLookup|rotorSample|lookupTileQ|visitedLookup|exploration|'
                  r'Certificate|\bW\b|\bstep\b|\brun\b|parities|heading|budget')
BOUNDARY = re.compile(r'Classical|choose|choice|noncomputable|decide \(R\.|R\.π|PiDom')
operational = ['C2Reads', 'c2ReadsOf', 'C2Read', 'C2Read.cell', 'c2RotorsOk', 'c2F0Ok', 'c2F1Ok', 'c2PiCheck', 'c2PiOk',
               'c2ReadsF0', 'c2ReadsF1', 'c2PiReadsAt', 'c2ReadsPi', 'C2Read.check', 'C2Evidence', 'C2Evidence.accepted',
               'c2Verdict', 'c2Core', 'C2Outcome', 'C2Outcome.observation', 'C2Outcome.reads', 'C2Outcome.transcript',
               'c2Compare', 'c2Observe']
statement_side = ['C2Read.AgreesWith', 'C2Outcome.IsIncomplete', 'C2Outcome.IsAccepted', 'C2Outcome.IsRejected']
expected_line = {'C2Reads': FREE, 'C2Read': FREE, 'C2Read.cell': FREE, 'c2RotorsOk': PROP, 'c2F0Ok': PROP, 'c2F1Ok': PROP,
                 'c2PiCheck': PROP, 'c2PiOk': PROP, 'c2ReadsF0': FREE, 'c2ReadsF1': FREE, 'c2PiReadsAt': FREE, 'c2ReadsPi': FREE,
                 'C2Read.check': PROP, 'C2Evidence': FREE, 'C2Evidence.accepted': FREE, 'c2Verdict': PROP, 'c2Core': PROP,
                 'C2Outcome': FREE, 'C2Outcome.observation': FREE, 'C2Outcome.reads': FREE, 'C2Outcome.transcript': FREE,
                 'c2ReadsOf': CLASSICAL, 'c2Compare': CLASSICAL, 'c2Observe': CLASSICAL}
boundary = ('c2ReadsOf', 'c2Compare', 'c2Observe')

print('== (a) operational purity and the M1 boundary')
all_op = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|inductive) ([\w.']+)", src)
report(f'the def/structure/inductive declarations of the four modules are exactly the {len(operational)} operational and '
       f'{len(statement_side)} statement-side ones', sorted(all_op) == sorted(operational + statement_side))
for n in operational + statement_side:
    b = block(n)
    f = sorted(set(FORB.findall(b)))
    report(f'{n}: no forbidden token in its source block (found: {f or "none"})', not f)
    bt = BOUNDARY.findall(re.sub(r'^noncomputable ', '', b) if n in boundary else b)
    if n == 'c2ReadsOf':
        report('c2ReadsOf: its boundary tokens are exactly the decisions and the guarded read (decide (R., PiDom, R.π)',
               set(bt) == {'decide (R.', 'PiDom', 'R.π'})
    else:
        report(f'{n}: no classical, choice, noncomputable (except the boundary keyword), decide (R., R.π or PiDom token', not bt)
ro = block('c2ReadsOf')
for need in ('decide (R.F0 x)', 'decide (R.F1 x)', 'if h : R.erase.PiDom x then some (R.π ⟨x, h⟩) else none'):
    report(f'c2ReadsOf reads {need!r}', need in ro)
report('c2ReadsOf decides exactly two record predicates and one domain (two decide, one if h :)',
       ro.count('decide (') == 2 and ro.count('if h :') == 1)
report('open Classical in occurs exactly once in the four modules, immediately before c2ReadsOf (its docstring between)',
       len(re.findall(r'(?m)^open Classical in$', src)) == 1 and
       re.search(r'(?m)^open Classical in\n/--(?:(?!-/).)*-/\nnoncomputable def c2ReadsOf ', src, flags=re.S) is not None)
report('Classical occurs nowhere else outside comments', [l for l in code.splitlines() if 'Classical' in l] == ['open Classical in'])
report('noncomputable occurs only as the keyword of c2ReadsOf, c2Compare, c2Observe',
       sorted(re.findall(r'(?m)^noncomputable def (\w+)', code)) == sorted(boundary) and code.count('noncomputable') == 3)
sigs = {'c2ReadsOf': 'StoredArcState → C2Reads',
        'c2Core': 'C2Reads → List (Cell × Rotor) → SymbolTable → ReplayResult → SymbolTable → ReplayResult → List Cell → C2Evidence',
        'c2Verdict': 'List (Cell × Rotor) → SymbolTable → ReplayResult → SymbolTable → ReplayResult → List C2Read → List C2Read → List C2Read → C2Evidence',
        'c2Compare': 'StoredArcState → Observation → SymbolTable → Nat → C2Outcome',
        'c2Observe': '(R : StoredArcState) → ({ c // ¬R.Material c } → Rotor) → ({ u // ¬R.erase.NDom u } → Bool) → Nat → SymbolTable → Nat → C2Outcome',
        'c2RotorsOk': 'SymbolTable → List (Cell × Rotor) → Bool', 'c2F0Ok': 'C2Reads → SymbolTable → ReplayResult → Bool',
        'c2F1Ok': 'C2Reads → SymbolTable → ReplayResult → Bool', 'c2PiCheck': 'C2Reads → SymbolTable → Cell → Bool',
        'c2PiOk': 'C2Reads → SymbolTable → List Cell → Bool', 'c2ReadsF0': 'C2Reads → Nat → List Cell → List C2Read',
        'c2ReadsF1': 'C2Reads → Nat → List Cell → List C2Read', 'c2PiReadsAt': 'C2Reads → Nat → Cell → List C2Read',
        'c2ReadsPi': 'C2Reads → Nat → List Cell → List C2Read',
        'C2Read.check': 'SymbolTable → ReplayResult → SymbolTable → ReplayResult → C2Read → Bool'}
for n, s in sigs.items():
    report(f'printed signature of {n} is exactly {s!r} (no index, proof, oracle beyond c2Observe\'s two, or extra interface)',
           PS.get(n) == s)
for n, exp in expected_line.items():
    report(f'kernel-audit line of {n}: {KA.get(n)!r} (expected {exp!r})', KA.get(n) == exp)
for n in statement_side:
    report(f'kernel-audit line of the statement-side predicate {n}: {KA.get(n)!r} (expected {FREE!r})', KA.get(n) == FREE)
readers = {'c2RotorsOk': ('tableSymbols',), 'c2F0Ok': ('tableExchanged',), 'c2F1Ok': ('tableExchanged',),
           'c2PiCheck': ('tableSymbols',), 'c2PiOk': ('c2PiCheck',), 'C2Read.check': ('tableExchanged', 'tableSymbols'),
           'c2Verdict': ('c2RotorsOk', 'C2Read.check'), 'c2Core': ('c2Verdict',)}
for n, rd in readers.items():
    report(f'the [propext] core definition {n} reads {rd} (the decoder footprint)', all(r in block(n) for r in rd))
for n in [n for n, e in expected_line.items() if e == FREE]:
    report(f'the axiom-free {n} reads neither tableSymbols nor tableExchanged',
           'tableSymbols' not in block(n) and 'tableExchanged' not in block(n))
report('the reviewed decoder readers are [propext]: tableSymbols, tableExchanged', KA.get('tableSymbols') == PROP and KA.get('tableExchanged') == PROP)

print('== (b) the guarded π clause')
pc = block('c2PiCheck')
report('c2PiCheck matches the guarded read I.pi x: none => true (vacuous), some v => the stored value against the parity '
       'of the ORIGINAL table; no other arm, no default parity',
       'match I.pi x with' in pc and '| none => true' in pc and '| some v => decide (v = parity (tableSymbols F x))' in pc
       and pc.count('=>') == 2 and not re.search(r'\(0 : Parity\)|\(1 : Parity\)|⟨0,|⟨1,', pc))
report('c2PiOk is the guarded check over the generated Π list', 'pi.all (c2PiCheck I F)' in block('c2PiOk'))
s = PS['c2PiOk_readsOf_iff']
report('printed c2PiOk_readsOf_iff is EXACTLY the reviewed clause over the generated list with the record\'s own guard: '
       '"c2PiOk (c2ReadsOf R) F pi = true ↔ ∀ (x : Cell), x ∈ pi → ∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (tableSymbols F x)"',
       s == '∀ (R : StoredArcState) (F : SymbolTable) (pi : List Cell), c2PiOk (c2ReadsOf R) F pi = true ↔ ∀ (x : Cell), x ∈ pi → '
            '∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (tableSymbols F x)')
report('the reviewed clause of candidateCriterion_of_observation has the same guard form (∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity …)',
       '∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (lapIter j blank x)' in PS['candidateCriterion_of_observation'])
report('StoredArcState.π_irrel: the stored value does not depend on the membership proof (its [propext] is the footprint of '
       'the reviewed StoredArcState type, itself [propext])',
       PS.get('StoredArcState.π_irrel') == '∀ (R : StoredArcState) (x : Cell) (hx hx\' : R.erase.PiDom x), R.π ⟨x, hx⟩ = R.π ⟨x, hx\'⟩'
       and KA.get('StoredArcState.π_irrel') == PROP and KA.get('StoredArcState') == PROP)
report('the proof of c2PiOk_readsOf_iff uses StoredArcState.π_irrel (independence from the membership proof)',
       'StoredArcState.π_irrel' in block('c2PiOk_readsOf_iff'))
report('c2PiOk_readsOf_vacuous: vacuous truth outside the domain',
       PS.get('c2PiOk_readsOf_vacuous', '').endswith('(∀ (x : Cell), x ∈ pi → ¬R.erase.PiDom x) → c2PiOk (c2ReadsOf R) F pi = true'))
report('c2ReadsPi_pi_in_dom: π values are read only within R\'s own domain ("R.erase.PiDom x ∧ ∃ hx, R.π ⟨x, hx⟩ = v")',
       PS.get('c2ReadsPi_pi_in_dom', '').endswith('C2Read.pi n x v ∈ c2ReadsPi (c2ReadsOf R) k L → R.erase.PiDom x ∧ ∃ hx, R.π ⟨x, hx⟩ = v'))
report('c2ReadsPi_pi_guarded: each value read is accompanied by its positive domain decision',
       PS.get('c2ReadsPi_pi_guarded', '').endswith('C2Read.pi n x v ∈ c2ReadsPi I k L → C2Read.piDom n x true ∈ c2ReadsPi I k L'))
report('c2_pi_iff: the guarded comparison is the π clause of candidateCriterion_of_observation at T_j',
       '(c2PiOk (c2ReadsOf R) (tableOfSnapshot c.snd) pi = true ↔ ∀ (x : Cell), (observeArcs blank j).erase.PiDom x → '
       '∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (lapIter j blank x))' in PS['c2_pi_iff'])
report('c2_piDom_identification: the Π-domain identification is DERIVED from the three preceding comparisons, through '
       'the reviewed criterion_piDom_iff_record',
       PS['c2_piDom_identification'].endswith('(c2RotorsOk (tableOfSnapshot c.snd) (observation R o ov fuel₀).rotors = true → '
       'c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.snd) r₁ = true → c2F1Ok (c2ReadsOf R) F₁ r₂ = true → ∀ (x : Cell), x ∈ pi ↔ R.erase.PiDom x)')
       and 'criterion_piDom_iff_record' in block('c2_piDom_identification'))
report('no theorem hypothesis assumes a Π-domain equality (no "PiDom x ↔" before the first ∃ in the correctness statements)',
       all('PiDom x ↔' not in PS[n].split('∃ j,')[0] for n in ('c2_accepted_iff', 'c2_rejected_iff', 'c2_compatibility',
           'c2_criterionLists_iff', 'c2_piDom_identification', 'c2_pi_iff', 'c2_evidence_iff')))

print('== (c) original-versus-lap timestamps')
report('c2F0Ok compares with tableExchanged F r₁ (ORIGINAL table) over traceCountOne r₁',
       '(traceCountOne r₁).all (fun x => decide (I.f0 x = tableExchanged F r₁ x))' in block('c2F0Ok'))
report('c2F1Ok compares with tableExchanged F₁ r₂ (computed LAP table) over traceCountOne r₂',
       '(traceCountOne r₂).all (fun x => decide (I.f1 x = tableExchanged F₁ r₂ x))' in block('c2F1Ok'))
report('c2RotorsOk reads tableSymbols F (ORIGINAL table)', 'rotorOf (tableSymbols F p.1)' in block('c2RotorsOk'))
ck = block('C2Read.check')
report('C2Read.check: F0 against tableExchanged F r₁, F1 against tableExchanged F₁ r₂, π against parity (tableSymbols F x)',
       '| .f0 _ x b => decide (b = tableExchanged F r₁ x)' in ck and '| .f1 _ x b => decide (b = tableExchanged F₁ r₂ x)' in ck
       and '| .pi _ x v => decide (v = parity (tableSymbols F x))' in ck and '| .piDom _ _ _ => true' in ck)
report('c2Core passes F, r₁, F₁, r₂ to c2Verdict with the F0 reads over traceCountOne r₁, the F1 reads over traceCountOne r₂ '
       'and the Π reads over pi', norm('c2Verdict rotors F r₁ F₁ r₂ (c2ReadsF0 I 0 (traceCountOne r₁)) (c2ReadsF1 I 0 (traceCountOne r₂)) (c2ReadsPi I 0 pi)') in norm(block('c2Core')))
vd = norm(block('c2Verdict'))
report('c2Verdict: c2RotorsOk F rotors and C2Read.check F r₁ F₁ r₂ on each collected list',
       'c2RotorsOk F rotors' in vd and vd.count('.all (C2Read.check F r₁ F₁ r₂)') == 3 and 'readsF0 ++ readsF1 ++ readsPi' in vd)
for n, rhs in (('c2Core_f0Ok', 'c2F0Ok I F r₁'), ('c2Core_f1Ok', 'c2F1Ok I F₁ r₂'), ('c2Core_piOk', 'c2PiOk I F pi'),
               ('c2Core_rotorsOk', 'c2RotorsOk F rotors')):
    report(f'printed {n}: the decided verdict is {rhs}', PS[n].endswith(f'= {rhs}'))
report('printed c2F0Ok_readsOf_iff: R.F0 against tableExchanged F r₁ on traceCountOne r₁',
       PS['c2F0Ok_readsOf_iff'].endswith('c2F0Ok (c2ReadsOf R) F r₁ = true ↔ ∀ (x : Cell), x ∈ traceCountOne r₁ → (R.F0 x ↔ tableExchanged F r₁ x = true)'))
report('printed c2F1Ok_readsOf_iff: R.F1 against tableExchanged F₁ r₂ on traceCountOne r₂',
       PS['c2F1Ok_readsOf_iff'].endswith('c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔ ∀ (x : Cell), x ∈ traceCountOne r₂ → (R.F1 x ↔ tableExchanged F₁ r₂ x = true)'))
report('printed c2_f0_iff: stage j (lapIter j blank)',
       '(c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.snd) r₁ = true ↔ ∀ (x : Cell), visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))' in PS['c2_f0_iff'])
report('printed c2_f1_iff: stage j + 1 (lapIter (j + 1) blank), the lap table F₁',
       '(c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔ ∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))' in PS['c2_f1_iff'])
report('printed c2_rotors_iff: the captured values against T_j (lapIter j blank)',
       '(c2RotorsOk (tableOfSnapshot c.snd) rotors = true ↔ ∀ (p : Cell × Rotor), p ∈ rotors → p.snd = rotorOf (lapIter j blank p.fst))' in PS['c2_rotors_iff'])
report('printed c2_pi_iff: T_j (lapIter j blank)', 'parity (lapIter j blank x)' in PS['c2_pi_iff'] and 'lapIter (j + 1)' not in PS['c2_pi_iff'])
report('printed c2_exchange_decisions: the decision of F on r₁ is Exchanged of F, that of F₁ on r₂ is Exchanged of F₁',
       PS['c2_exchange_decisions'].endswith('(∀ (x : Cell), tableExchanged F r₁ x = true ↔ Exchanged (tableSymbols F) x) ∧ ∀ (x : Cell), tableExchanged F₁ r₂ x = true ↔ Exchanged (tableSymbols F₁) x'))

print('== (d) incomplete versus rejected')
oc = block('C2Outcome')
ctors = re.findall(r'(?m)^  \| (\w+)', oc)
report(f'C2Outcome has exactly six constructors {ctors}',
       ctors == ['observationIncomplete', 'firstIncomplete', 'secondIncomplete', 'fossilsIncomplete', 'accepted', 'rejected'])
ii = block('C2Outcome.IsIncomplete')
report('C2Outcome.IsIncomplete: True on the four incomplete constructors, False on accepted and rejected',
       all(re.search(r'\| \.' + c + r'[ _]*=> True', ii) for c in ctors[:4]) and all(re.search(r'\| \.' + c + r'[ _]*=> False', ii) for c in ctors[4:]))
cb = block('c2Compare')
lines = cb.split('\n')
mi = [i for i, l in enumerate(lines) if l.strip().startswith('match ')]
report('c2Compare matches obs FIRST, with .exhausted _ => .observationIncomplete obs F',
       lines[mi[0]].strip() == 'match obs with' and lines[mi[0] + 1].strip() == '| .exhausted _ => .observationIncomplete obs F')
ci = [i for i, l in enumerate(lines) if '| .complete r₁ F₁ r₂ sites rs pi =>' in l]
report('c2Compare invokes c2Core only in the .complete arm and produces .accepted/.rejected only there',
       len(ci) == 1 and all(i > ci[0] for i, l in enumerate(lines) if 'c2Core' in l or '.accepted' in l or '.rejected' in l))
report('c2Compare propagates the three pipeline failure branches with their evidence',
       '| .firstIncomplete r₁ => .firstIncomplete obs F r₁' in cb and '| .secondIncomplete r₁ F₁ r₂ => .secondIncomplete obs F r₁ F₁ r₂' in cb
       and '| .fossilsIncomplete r₁ F₁ r₂ sites rs => .fossilsIncomplete obs F r₁ F₁ r₂ sites rs' in cb)
report('printed c2Compare_reads_of_incomplete', PS['c2Compare_reads_of_incomplete'].endswith('(c2Compare R obs F fuel).IsIncomplete → (c2Compare R obs F fuel).reads = []'))
report('printed c2Compare_incomplete_iff', PS['c2Compare_incomplete_iff'].endswith('(c2Compare R obs F fuel).IsIncomplete ↔ ¬obs.IsComplete ∨ ∀ (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell), tableFossilPipeline F fuel ≠ TableFossilOutcome.complete r₁ F₁ r₂ sites rs pi'))
report('printed c2Compare_definitive_iff (Observation.IsComplete and TableFossilOutcome.complete)', PS['c2Compare_definitive_iff'].endswith('(c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected ↔ obs.IsComplete ∧ ∃ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F fuel = TableFossilOutcome.complete r₁ F₁ r₂ sites rs pi'))
report('printed c2Compare_exclusive', PS['c2Compare_exclusive'].endswith('¬((c2Compare R obs F fuel).IsAccepted ∧ (c2Compare R obs F fuel).IsRejected)'))
report('printed c2Compare_exists_fuel (∃ N, ∀ (fuel : Nat), N ≤ fuel →)', PS['c2Compare_exists_fuel'].endswith('obs.IsComplete → ∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected'))
report('printed c2Compare_stable', PS['c2Compare_stable'].endswith('(c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected → fuel ≤ fuel\' → c2Compare R obs F fuel\' = c2Compare R obs F fuel'))
report('printed c2Compare_of_exhausted: an exhausted observation is an incomplete input',
       PS['c2Compare_of_exhausted'].endswith('c2Compare R (Observation.exhausted s) F fuel = C2Outcome.observationIncomplete (Observation.exhausted s) F'))
report('printed c2Compare_exhausted_incomplete: definitive at no fuel',
       PS['c2Compare_exhausted_incomplete'].endswith('(c2Compare R (Observation.exhausted s) F fuel).IsIncomplete ∧ ¬((c2Compare R (Observation.exhausted s) F fuel).IsAccepted ∨ (c2Compare R (Observation.exhausted s) F fuel).IsRejected)'))
report('the existence of fuel and the stability cite the reviewed pipeline theorems (no hidden budget in a definition)',
       'tableFossilPipeline_exists_fuel' in block('c2Compare_exists_fuel') and 'tableFossilPipeline_stable' in block('c2Compare_stable'))

print('== (e) captured rotor reuse')
report('c2Compare binds the rotors from the captured observation (| .completed _ rotors _ =>) and passes them to c2Core',
       '| .completed _ rotors _ =>' in cb and 'c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi' in cb)
for n in operational:
    if n == 'c2Observe': continue
    b = block(n)
    report(f'{n}: no oracle o/ov and no rotor or visitedness lookup in its source block',
           not re.search(r'\bo\b|\bov\b|rotorLookup|rotorSample|lookupTileQ|visitedLookup', b))
ob = norm(block('c2Observe'))
report('c2Observe passes o and ov to the reviewed observation only', ob.endswith(':= c2Compare R (observation R o ov fuel₀) F fuel')
       and len(re.findall(r'\bo\b', ob)) == 2 and len(re.findall(r'\bov\b', ob)) == 2)
report('printed c2Compare_transcript: the outcome\'s transcript is the captured one', PS['c2Compare_transcript'].endswith('(c2Compare R obs F fuel).transcript = obs.transcript'))
report('printed c2Observe_transcript: the observer\'s captured transcript is preserved', PS['c2Observe_transcript'].endswith('(c2Observe R o ov fuel₀ F fuel).transcript = (observation R o ov fuel₀).transcript'))
report('C2Outcome.transcript projects the captured observation\'s transcript', 'out.observation.transcript' in block('C2Outcome.transcript'))
report('no new Query/transcript/question type is declared', not re.search(r'(?m)^(?:inductive|structure) \w*(Query|Transcript|Question)', src))

print('== (f) executed stored-read accounting')
cr = block('C2Read')
report(f'C2Read has exactly four constructors {re.findall(r"(?m)^  [|] (\\w+)", cr)}', re.findall(r'(?m)^  \| (\w+)', cr) == ['f0', 'f1', 'piDom', 'pi'])
report('c2Verdict takes no read shape (C2Reads absent from its signature): the verdict uses only the recorded answers',
       'C2Reads' not in PS['c2Verdict'])
report('printed c2Core_eq_verdict: collect, then decide', PS['c2Core_eq_verdict'].endswith('c2Core I rotors F r₁ F₁ r₂ pi = c2Verdict rotors F r₁ F₁ r₂ (c2ReadsF0 I 0 (traceCountOne r₁)) (c2ReadsF1 I 0 (traceCountOne r₂)) (c2ReadsPi I 0 pi)'))
report('printed c2Core_reads_mem: every read in its generated domain', PS['c2Core_reads_mem'].endswith('e ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads → (∃ n x b, e = C2Read.f0 n x b ∧ x ∈ traceCountOne r₁) ∨ (∃ n x b, e = C2Read.f1 n x b ∧ x ∈ traceCountOne r₂) ∨ (∃ n x b, e = C2Read.piDom n x b ∧ x ∈ pi) ∨ ∃ n x v, e = C2Read.pi n x v ∧ x ∈ pi'))
report('printed c2Core_reads_length_le (with 2 * pi.length)', PS['c2Core_reads_length_le'].endswith('(c2Core I rotors F r₁ F₁ r₂ pi).reads.length ≤ (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length'))
report('printed c2Core_det (agreement with C2Read.AgreesWith gives the same evidence)', PS['c2Core_det'].endswith('(∀ (e : C2Read), e ∈ (c2Core I rotors F r₁ F₁ r₂ pi).reads → C2Read.AgreesWith I\' e) → c2Core I\' rotors F r₁ F₁ r₂ pi = c2Core I rotors F r₁ F₁ r₂ pi'))
report('printed mem_c2ReadsF0: the n-th cell read at position k + n with the answer used', PS['mem_c2ReadsF0'].endswith('e ∈ c2ReadsF0 I k L ↔ ∃ n h, e = C2Read.f0 (k + n) L[n] (I.f0 L[n])'))
report('printed c2Compare_det_reads (records agreeing on the recorded reads give the same outcome)', PS['c2Compare_det_reads'].endswith('(∀ (e : C2Read), e ∈ (c2Compare R obs F fuel).reads → C2Read.AgreesWith (c2ReadsOf R\') e) → c2Compare R\' obs F fuel = c2Compare R obs F fuel'))

print('== (g) both directions of compatibility')
PKG = 'RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧ VisOracleCorrect blank blank_blockAligned j R.erase ov'
HYP = ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel₀ : Nat), '
       'RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → VisOracleCorrect blank blank_blockAligned i R.erase ov → '
       '(exploration R ov fuel₀).queue = [] → ∀ (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives)), '
       'c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates → ∀ (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) '
       '(r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell), '
       'tableFossilPipeline (tableOfSnapshot c.snd) fuel = TableFossilOutcome.complete r₁ F₁ r₂ sites rs pi → ')
HEAD = ('∃ j, j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧ (∀ (x : Cell), visitedIter j blank emptyVisited x = true ↔ '
        'x ∈ (exploration R ov fuel₀).positives) ∧ visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧ ')
ACC = f'((c2Observe R o ov fuel₀ (tableOfSnapshot c.snd) fuel).IsAccepted ↔ {PKG})'
REJ = f'((c2Observe R o ov fuel₀ (tableOfSnapshot c.snd) fuel).IsRejected ↔ ¬({PKG}))'
report('printed c2_accepted_iff is EXACTLY: the hypotheses (authenticity at i, a completed observation, a replay candidate, '
       'complete geometry) and ∃ j, odd, T_j, the visited presentation, the visited equality, and IsAccepted ↔ the package',
       PS['c2_accepted_iff'] == HYP + HEAD + ACC)
report('printed c2_rejected_iff is EXACTLY the same with IsRejected ↔ ¬(the package)', PS['c2_rejected_iff'] == HYP + HEAD + REJ)
report('printed c2_compatibility: one j for both, and definiteness',
       PS['c2_compatibility'] == HYP + HEAD + ACC + ' ∧ ' + REJ + ' ∧ ((c2Observe R o ov fuel₀ (tableOfSnapshot c.snd) fuel).IsAccepted ∨ (c2Observe R o ov fuel₀ (tableOfSnapshot c.snd) fuel).IsRejected)')
for n in ('c2_accepted_iff', 'c2_rejected_iff', 'c2_compatibility'):
    h = PS[n].split('∃ j,')[0]
    report(f'{n}: its hypotheses say nothing about j and assume no rotor equality, Π-domain equality, CriterionLists or list presentation',
           not re.search(r'\bj\b|rotorOf|PiDom|CriterionLists|rotorLookup|↔', h))
report('the proof of c2_accepted_iff goes through candidate_fossils_criterion and the reviewed observation correspondence',
       all(t in block('c2_accepted_iff') for t in ('candidate_fossils_criterion', 'visitedIter_eq_of_positives', 'visOracleCorrect_of_visited_eq', 'c2_criterionLists_iff', 'candidate_fossils_symbols')))
report('candidate_fossils_symbols is derived from the reviewed candidate_fossils (identified by returnTime_inj)',
       all(t in block('candidate_fossils_symbols') for t in ('candidate_fossils D₀', 'returnTime_inj', 'candidate_table_symbols')))
report('printed c2_criterionLists_iff: acceptance ⇔ CriterionLists over E, the two count-one lists and the generated Π list (no authenticity hypothesis)',
       PS['c2_criterionLists_iff'].endswith('((c2Core (c2ReadsOf R) (observation R o ov fuel₀).rotors (tableOfSnapshot c.snd) r₁ F₁ r₂ pi).accepted = true ↔ CriterionLists R o j (exploration R ov fuel₀).positives (traceCountOne r₁) (traceCountOne r₂) pi)')
       and 'RealisesArcs' not in PS['c2_criterionLists_iff'])

print('== (h) no operational input')
for n in ('c2_accepted_iff', 'c2_rejected_iff', 'c2_compatibility', 'c2_criterionLists_iff', 'c2_piDom_identification',
          'c2_rotors_iff', 'c2_f0_iff', 'c2_f1_iff', 'c2_pi_iff', 'c2_evidence_iff', 'c2_comparisons_iff', 'candidate_fossils_symbols',
          'candidate_table_symbols'):
    p = PS[n]; first = re.search(r'\bj\b', p)
    report(f'{n}: j appears only under ∃ (first occurrence in "∃ j,")', first is not None and p[first.start() - 2:first.start()] == '∃ ')
for n in operational:
    s = PS.get(n, '')
    report(f'{n}: its printed signature takes no index, proof, history, certificate or period',
           not re.search(r'RealisesArcs|OracleCorrect|returnTime|lapIter|Certificate|CurvePeriod|historyParity|BlankReplayState|∀|=', s))

print('== (i) the determinism chain')
dc = PS['c2Observe_det_chain']
hyp = '(∀ (q : Query), q ∈ (observation R o ov fuel₀).transcript → Query.AgreesWith R o\' ov\' q) → '
concl = ('observation R o\' ov\' fuel₀ = observation R o ov fuel₀ ∧ exploration R ov\' fuel₀ = exploration R ov fuel₀ ∧ '
         'List.map (fun c => (c.fst, tableOfSnapshot c.snd)) (blankReplay (exploration R ov\' fuel₀).positives).candidates = '
         'List.map (fun c => (c.fst, tableOfSnapshot c.snd)) (blankReplay (exploration R ov fuel₀).positives).candidates ∧ '
         'List.map (fun c => tableFossilPipeline (tableOfSnapshot c.snd) fuel) (blankReplay (exploration R ov\' fuel₀).positives).candidates = '
         'List.map (fun c => tableFossilPipeline (tableOfSnapshot c.snd) fuel) (blankReplay (exploration R ov fuel₀).positives).candidates ∧ '
         '∀ (F : SymbolTable), c2Observe R o\' ov\' fuel₀ F fuel = c2Observe R o ov fuel₀ F fuel')
report('printed c2Observe_det_chain: the single transcript-agreement hypothesis and the five conjuncts in the commission\'s '
       'order (observations, explorations, candidate data, geometry, comparisons)',
       dc == '∀ (R : StoredArcState) (o o\' : { c // ¬R.Material c } → Rotor) (ov ov\' : { u // ¬R.erase.NDom u } → Bool) (fuel₀ fuel : Nat), ' + hyp + concl)
dp = block('c2Observe_det_chain')
pos = [dp.find(t) for t in ('observation_det R o o\' ov ov\' fuel₀ h', 'observation_state', 'congrArg', 'List.map_map', 'rw [hO]')]
report(f'its proof derives the steps in order (observation_det, observation_state, congrArg, List.map_map, then hO): positions {pos}',
       all(p >= 0 for p in pos) and pos == sorted(pos))
report('printed c2Observe_det: agreement on the first observer execution\'s transcript gives the same outcome',
       PS['c2Observe_det'].endswith('(∀ (q : Query), q ∈ (observation R o ov fuel₀).transcript → Query.AgreesWith R o\' ov\' q) → c2Observe R o\' ov\' fuel₀ F fuel = c2Observe R o ov fuel₀ F fuel'))

print('== (j) the reviewed blocks are byte-identical to the prior evidence')
reviewed = '''candidateCriterion criterion_forward candidateCriterion_reverse criterion_piDom_iff_record CriterionLists criterionLists_iff
candidateCriterion_lists candidateCriterion_of_observation rotors_comparison_iff rotors_comparison_iff_visited observation_positives_eq_visited
visitedIter_eq_of_positives visOracleCorrect_of_visited_eq Observation Observation.rotors Observation.transcript Observation.IsComplete observation
observation_of_complete observation_of_pending observation_rotors_eq_of_complete observation_transcript_eq observation_det observation_state
observation_isComplete_iff exploration exploration_det observed_exploration_eq TableFossilOutcome tableFossilPipeline
tableFossilPipeline_complete_components tableFossilPipeline_complete_spec tableFossilPipeline_exists_fuel tableFossilPipeline_stable
tablePipeline_complete_components tableExchanged tableExchanged_iff tableLapTable_symbols traceCountOne mem_traceCountOne tablePiList
tableOfSnapshot tableOfSnapshot_symbols tableSymbols blankReplay blankReplay_candidate_sound_general candidate_fossils
candidate_fossils_observation candidate_fossils_criterion StoredArcState StoredArcState.erase StoredArcState.Material ObservableState.PiDom
ObservableState.NDom ObsPi RealisesArcs RealisesArcs.piDom_iff RotorOracleCorrect VisOracleCorrect StoredArcState.rotorLookup Query
Query.Lawful Query.AgreesWith W_returnTime_symbols W_returnTime_visited lapIter_succ' returnTime_inj observeArcs_eq_stageRecord
realisesArcs_iff_eq parity rotorOf Exchanged exchanged_iff'''.split()
same_st = [n for n in reviewed if n in RB and n in PB and RB[n] == PB[n]]
same_ka = [n for n in reviewed if n in KA and n in KP and KA[n] == KP[n]]
report(f'{len(reviewed)} reviewed printed blocks byte-identical to the prior evidence ({len(same_st)} identical)', len(same_st) == len(reviewed))
report(f'{len(reviewed)} reviewed kernel-audit lines identical to the prior evidence ({len(same_ka)} identical)', len(same_ka) == len(reviewed))

print('== (k) scope sentences')
phrases = ['M2 construction is continued within its recorded scope',
           'M1 is used only in its established sense of individual pointwise stored-field or domain reads',
           'the decisions `R.F0 x`, `R.F1 x` and `R.erase.PiDom x`, and the guarded read `R.π ⟨x, h⟩`',
           'mathematical operational model until U1 is resolved',
           'not claimed executable merely because its list processing is computable',
           'no trajectory or concrete candidate is evaluated',
           'no synthetic witness, Golly run, extraction or validation rerun',
           'adds no external question and regenerates no transcript',
           'conditional on input authenticity', 'not an authenticity test for arbitrary R',
           'no fold of the checker over the candidate population', 'no candidate labels', 'no Λ', 'procedure P',
           'achievement (c)', 'determination or non-determination claim on R', 'no parity recovery', 'residual elimination',
           'Addendum 4', '`arcsAtt` integration', 'complete stored-record construction']
for m in modules:
    hdr = norm(re.search(r'/-!(.*?)-/', mods[m], flags=re.S).group(1))
    miss = [p for p in phrases if p not in hdr]
    report(f'{m} module header carries every scope sentence (missing: {miss or "none"})', not miss)
rp = root/'docs/m6_c2_comparison_report.md'
if rp.exists():
    rt = norm(rp.read_text(encoding='utf-8'))
    miss = [p for p in phrases if p not in rt]
    report(f'the report carries every scope sentence (missing: {miss or "none"})', not miss)
    report('the report states the evaluation policy (collect-all) and the counting convention',
           'collect-all' in rt and 'counting convention' in rt)
    report('the report has the five sections the commission names (§A … §E)',
           all(s in rt for s in ('## A. Finite computation', '## B. M1 reads', '## C. Conditional semantic correctness', '## D. Termination', '## E. Unresolved representation issues')))
elif dryrun:
    print('PENDING  the report is absent (dry run only)')
else:
    report('the report docs/m6_c2_comparison_report.md exists', False)

print('== (l) no evaluation, no placeholder, imports and declaration counts')
report('no #eval, #reduce, #print, #check, example or run_cmd in the four modules', not re.search(r'#eval|#reduce|#print|#check|^example|run_cmd', code, re.M))
report('no sorry, admit, axiom, native_decide, unsafe or implemented_by (word boundaries, sources incl. comments)',
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no `by decide`, no simp with lemmas, no unfold of a definition (only `dsimp only` without lemmas and `delta` of new definitions)',
       not re.search(r'by decide|\bsimp\b|simp only \[|\bunfold\b|simp_all|simpa', code) and
       sorted(set(re.findall(r'delta (\w+)', code))) == ['c2Compare', 'c2PiCheck', 'c2PiReadsAt'])
imps = {m: re.findall(r'(?m)^import (\S+)', mods[m]) for m in modules}
report(f'imports as designed {imps}', imps == {
    'C2Reads': ['TurmiteLean.Parity.StoredArcs'],
    'C2Core': ['TurmiteLean.Parity.C2Reads', 'TurmiteLean.Parity.TableFossils'],
    'C2Compare': ['TurmiteLean.Parity.C2Core', 'TurmiteLean.Parity.Observation', 'TurmiteLean.Parity.BlankReplayObservation'],
    'C2Correctness': ['TurmiteLean.Parity.C2Compare', 'TurmiteLean.Parity.TableCandidateFossils', 'TurmiteLean.Parity.CriterionObservation']})
decl = re.compile(r"(?m)^(?:noncomputable )?(def|theorem|structure|inductive) ([\w.']+)")
counts = {m: len(decl.findall(mods[m])) for m in modules}
kinds = {}
for m in modules:
    for k, _ in decl.findall(mods[m]): kinds[k] = kinds.get(k, 0) + 1
report(f'declaration counts per module {counts} and kinds {kinds}', counts == {'C2Reads': 13, 'C2Core': 66, 'C2Compare': 45, 'C2Correctness': 14}
       and kinds == {'structure': 2, 'def': 24, 'inductive': 2, 'theorem': 110})
newnames = [n for m in modules for _, n in decl.findall(mods[m])]
report(f'every new declaration has a printed signature and a kernel record ({len(newnames)})', all(n in PS and n in KA for n in newnames))
report('no definition folds the checker over the candidate population (no operational block mentions candidates or blankReplay)',
       all('candidates' not in block(n) and 'blankReplay' not in block(n) for n in operational))
print(f'{npass} passed, {nfail} failed')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
