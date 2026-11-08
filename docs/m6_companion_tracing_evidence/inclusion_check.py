"""Inclusion checks of the m6-companion-tracing evidence against the m6-curve-tracing evidence (reads repository files
only). Adapted from docs/m6_curve_tracing_evidence/inclusion_check.py: prior := m6_curve_tracing, new :=
m6_companion_tracing, the six new modules (TableSites, TableComponentTrace, TableCompanionCollection, TableCompanions,
TableFossils, TableCandidateFossils). Equation lemmas minted for existing definitions are listed separately (expected:
none); equation/unfolding/simp records of the new definitions, if any, are listed among the auxiliaries and counted
(expected: none). Every new record is attributed to the new declaration it belongs to and classified by the generator
that produced it (the structure command for TableSiteReceipt, the inductive command for TableCompanionOutcome and
TableFossilOutcome, pattern matching (matchers, structural recursion and sparse case analyses) and abstracted proofs).
The operational definitions of the companion tracing are checked against the exact expected kernel-audit lines: none
may depend on Classical.choice or Quot.sound; the only exceptions to "does not depend on any axioms" are the
definitions that read the decoder tableSymbols (through the reviewed tableExchanged, tableTrace, tableOriginTrace or
tablePipeline), whose single entry is propext. The reused otherEntry keeps its reviewed line ("does not depend on any
axioms"). The statement-side definitions (DescribesComponent, FossilEquiv) are reported with their audit lines; they
occur in theorem statements only. Every verdict is collected in one flag and the script ends with
sys.exit(0 if ok else 1), so a failed check returns a nonzero exit status (parsing errors still stop it with an
exception, also nonzero). The root is the repository unless the environment variable INCLUSION_ROOT names another
(used only for a scratch dry run and for the failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_curve_tracing_evidence'
new_dir = root/'docs/m6_companion_tracing_evidence'
modules = ('TableSites', 'TableComponentTrace', 'TableCompanionCollection', 'TableCompanions', 'TableFossils',
           'TableCandidateFossils')
ok = True
def check(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
def blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :', line)
        if m and not line.startswith(' '):
            cur = m.group(1)
            assert cur not in out, ('duplicate', cur)
            out[cur] = [line]
        else:
            assert cur is not None and line.startswith(' '), ('unparsed line', path, line[:80])
            out[cur].append(line)
    return {k: '\n'.join(v) for k, v in out.items()}
P = blocks(prior_dir/'theorem_statements.txt'); N = blocks(new_dir/'theorem_statements.txt')
missing = [k for k in P if k not in N]
changed = [k for k in P if k in N and P[k] != N[k]]
added = sorted(set(N) - set(P))
def module_names(paths):
    """The named declarations of the given modules, by the statement generator's own rule."""
    declaration = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
    names = []; kinds = {}
    for path in paths:
        scopes = []
        for line in path.read_text(encoding='utf-8').splitlines():
            ns = re.match(r"^namespace\s+([\w.]+)\s*$", line); sec = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
            end = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
            if ns: scopes.append(('namespace', ns.group(1)))
            elif sec: scopes.append(('section', sec.group(1)))
            elif end: scopes.pop()
            elif (d := declaration.match(line)):
                full = '.'.join([n for k, n in scopes if k == 'namespace'] + [d.group(1)])
                names.append(full)
                kinds[full[len('TurmiteLean.Parity.'):]] = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(\w+)", line).group(1)
        assert not scopes, path
    return [n[len('TurmiteLean.Parity.'):] for n in names], kinds
expected_list, kinds = module_names([root/f'TurmiteLean/Parity/{m}.lean' for m in modules])
expected = sorted(expected_list)
assert len(expected) == len(set(expected))
bad_words = [l for l in (new_dir/'theorem_statements.txt').read_text(encoding='utf-8').splitlines() if re.search(r'error|warning', l, re.I)]
print(f'prior named signatures: {len(P)}; regenerated: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; added: {len(added)}')
check('every prior named signature is present and unchanged', not missing and not changed)
check(f"added == the new modules' declarations ({len(expected)} expected)", added == expected)
kc = {}
for n in expected: kc[kinds[n]] = kc.get(kinds[n], 0) + 1
print('declaration kinds of the added names:', dict(sorted(kc.items())))
per = {}
for m in modules:
    names_m, kinds_m = module_names([root/f'TurmiteLean/Parity/{m}.lean'])
    kk = {}
    for n in names_m: kk[kinds_m[n]] = kk.get(kinds_m[n], 0) + 1
    per[m] = (len(names_m), dict(sorted(kk.items())))
print('added declarations per module:', per)
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
# kernel records (record names may contain a prime: the name is matched up to "' " followed by the verdict)
def recs(path): return path.read_text(encoding='utf-8').splitlines()
KP = recs(prior_dir/'kernel_axiom_audit.txt'); KN = recs(new_dir/'kernel_axiom_audit.txt')
check('every regenerated record line is a quoted record', all(l.startswith("'") for l in KN))
sKN = set(KN)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; regenerated: {len(KN)}; prior missing (record line, axiom list included): {len(kmissing)}; new records: {len(KN)-len(KP)}')
check('every prior kernel record is present with an identical axiom line', not kmissing)
std = {'propext', 'Classical.choice', 'Quot.sound'}
rec = re.compile(r"^'(TurmiteLean\.Parity\.\S+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$")
nonstd = []
for l in KN:
    m = rec.match(l)
    assert m, l
    used = set(m.group(3).split(', ')) if m.group(3) else set()
    if not used <= std: nonstd.append(l)
check(f'every record uses only propext, Classical.choice and Quot.sound (exceptions: {len(nonstd)})', not nonstd)
sKP = set(KP)
newrecs = [l for l in KN if l not in sKP]
newnames = set(expected)
def owner(n):
    # longest new declaration name that is the record name or a prefix of it (the record itself or an auxiliary)
    best = None
    for d in newnames:
        if n == d or n.startswith(d + '.'):
            if best is None or len(d) > len(best): best = d
    return best
attributed = []; other = []
for l in newrecs:
    n = rec.match(l).group(1)[len('TurmiteLean.Parity.'):]
    (attributed if owner(n) else other).append(n)
cnt = {}
for l in newrecs:
    m = rec.match(l)
    key = m.group(3) if m.group(3) else 'none'
    cnt[key] = cnt.get(key, 0) + 1
selfrecs = [n for n in attributed if n in newnames]
aux = [n for n in attributed if n not in newnames]
eqlemmas = [n for n in other if re.search(r'\.(eq_\d+|eq_def|eq_unfold)$|_simp_\d|\._unfold$|\.congr_simp$', n)]
print(f'new records attributable to the new declarations (themselves or their auxiliaries): {len(attributed)} '
      f'({len(selfrecs)} the declarations themselves, {len(aux)} generated auxiliaries); other new records: {len(other)}')
check('every new declaration has its own kernel record', set(selfrecs) == newnames)
structure_parts = {'mk', 'rec', 'recOn', 'casesOn', 'noConfusion', 'noConfusionType', 'ctorIdx', '_sizeOf_1', '_sizeOf_inst',
                   'mk._flat_ctor', 'mk.inj', 'mk.injEq', 'mk.noConfusion', 'mk.sizeOf_spec'}
# the inductive command: type-level records, then per constructor: the constructor and its generated companions
inductive_type_parts = {'rec', 'recOn', 'casesOn', 'noConfusion', 'noConfusionType', 'ctorIdx', 'ctorElim',
                        'ctorElimType', '_sizeOf_1', '_sizeOf_inst', 'below', 'brecOn'}
src_all = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
constructors = {}
for t in src_all.values():
    for im in re.finditer(r'(?m)^inductive (\w+) where\n((?:  .*\n)+)', t):
        constructors[im.group(1)] = tuple(re.findall(r'(?m)^  \| (\w+)', im.group(2)))
print('inductive types and constructors read from the sources:', constructors)
constructor_parts = ('', '.elim', '.inj', '.injEq', '.noConfusion', '.sizeOf_spec')
def classify(n):
    d = owner(n); suf = n[len(d) + 1:]
    if kinds.get(d) == 'structure':
        return 'structure field' if '.' not in suf and not suf.startswith('_') and suf not in structure_parts else (
            'structure (generated by the structure command)' if suf in structure_parts else 'UNEXPECTED')
    if kinds.get(d) == 'inductive':
        if suf in inductive_type_parts or any(suf == c + p for c in constructors.get(d, ()) for p in constructor_parts):
            return 'inductive (generated by the inductive command: recursor, cases, no-confusion, constructor index and eliminator, size-of; the constructors with their eliminator, injectivity, no-confusion and size-of equation)'
        return 'UNEXPECTED'
    if suf in ('_f', '_sunfold', '_unsafe_rec') or re.fullmatch(r'match_\d+(_\d+)*', suf) or re.fullmatch(r'_sparseCasesOn_\d+', suf):
        return 'pattern matching (matcher, structural-recursion and sparse case-analysis auxiliaries of the equation compiler)'
    if re.fullmatch(r'_proof_\d+(_\d+)*', suf):
        return 'abstracted proof term (_proof_n)'
    if re.fullmatch(r'eq_\d+|eq_def|eq_unfold|_unfold', suf) or re.search(r'_simp_\d', suf) or suf == 'congr_simp':
        return 'EQUATION/SIMP RECORD'
    return 'UNEXPECTED'
classes = {}
for n in sorted(aux):
    c = classify(n); classes.setdefault(c, []).append(n)
for c in sorted(classes):
    print(f'  [{len(classes[c])}] {c}')
    for n in classes[c]: print('     auxiliary:', n, '<-', owner(n))
defeqs = classes.get('EQUATION/SIMP RECORD', [])
print('equation/unfolding/simp records of the new definitions:', len(defeqs), sorted(defeqs))
check('no auxiliary of an unexpected kind and no equation/simp record of a new definition',
      'UNEXPECTED' not in classes and not defeqs)
print('equation lemmas of existing definitions among the new records:', len(eqlemmas))
for n in sorted(eqlemmas): print('   equation lemma:', n)
for n in sorted(other): print('   other:', n)
check('no equation lemma of an existing definition, and no unattributed new record', not eqlemmas and not other)
print('axiom sets of the new records:', dict(sorted(cnt.items())))
# the operational definitions: exact expected kernel-audit lines
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
operational = {
    'traceStates': FREE, 'tableSites': PROP, 'TableSiteReceipt': FREE, 'TableSiteReceipt.mk': FREE,
    'tableSiteReceipts': PROP, 'tableOutcomeClosed': FREE, 'tableReceiptsClosed': FREE, 'tableCompanionArcs': FREE,
    'tableCompanionCells': FREE, 'TableCompanionOutcome': FREE, 'TableCompanionOutcome.originIncomplete': FREE,
    'TableCompanionOutcome.incomplete': FREE, 'TableCompanionOutcome.complete': FREE, 'tableCompanions': PROP,
    'TableFossilOutcome': FREE, 'TableFossilOutcome.firstIncomplete': FREE, 'TableFossilOutcome.secondIncomplete': FREE,
    'TableFossilOutcome.fossilsIncomplete': FREE, 'TableFossilOutcome.complete': FREE, 'tablePiList': FREE,
    'tableFossilPipeline': PROP}
ctors = [n for n in operational if '.' in n]
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN}
print('operational definitions and data types (the purity list), with their kernel-audit lines:')
for n, exp in operational.items():
    print(f'   {n}: {line_of.get(n)}')
check(f'every operational definition and data type has exactly its expected kernel-audit line ({len(operational)} checked)',
      all(line_of.get(n) == exp for n, exp in operational.items()))
check('no operational definition depends on Classical.choice or Quot.sound',
      all(line_of.get(n) in (FREE, PROP) for n in operational))
free = [n for n, exp in operational.items() if exp == FREE]; prop = [n for n, exp in operational.items() if exp == PROP]
print(f'does not depend on any axioms: {len(free)} {free}')
print(f'depends on [propext] only (they read the decoder tableSymbols through a reviewed [propext] reader): {len(prop)} {prop}')
check('the reused otherEntry keeps its reviewed line "does not depend on any axioms" (identical to the prior evidence)',
      line_of.get('otherEntry') == FREE and f"'TurmiteLean.Parity.otherEntry' {FREE}" in sKP)
check('the reviewed readers through which the decoder enters carry exactly [propext]: tableSymbols, tableExchanged, '
      'tableTrace, tableOriginTrace, tablePipeline (that each [propext] operational definition reads one of them, and no '
      'axiom-free one does, is checked on the source blocks by statement_correspondence_check.py)',
      all(line_of.get(n) == PROP for n in ('tableSymbols', 'tableExchanged', 'tableTrace', 'tableOriginTrace', 'tablePipeline')))
# the auxiliaries of the operational definitions carry no other axiom
op_aux = {n: line_of[n] for n in aux if owner(n) in operational}
print('auxiliaries of the operational definitions:', op_aux)
check('every auxiliary of an operational definition depends on no axioms or on propext only',
      all(v in (FREE, PROP) for v in op_aux.values()))
check('no abstracted proof (_proof_n) belongs to an operational definition',
      not [n for n in op_aux if '_proof_' in n])
check('the propext-carrying auxiliaries of the operational data types are exactly their generated injectivity theorems (.injEq)',
      sorted(n for n, v in op_aux.items() if v == PROP) == sorted(n for n in op_aux if n.endswith('.injEq')))
statement_side = ['DescribesComponent', 'FossilEquiv']
print('statement-side definitions (used in theorem statements only), with their kernel-audit lines:')
for n in statement_side: print(f'   {n}: {line_of.get(n)}')
check('the operational, statement-side and theorem declarations partition the new declarations',
      (set(operational) - set(ctors)) | set(statement_side) == {n for n in newnames if kinds[n] in ('def', 'structure', 'inductive')}
      and {n for n in newnames if kinds[n] not in ('def', 'structure', 'inductive')} == {n for n in newnames if kinds[n] == 'theorem'})
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
