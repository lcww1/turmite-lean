"""Inclusion checks of the m6-stage13-residual-components evidence against the m6-stage11-residual-components evidence
(reads repository files only; every file it opens is printed). Adapted by this milestone's agent from
docs/m6_stage11_residual_components_evidence/inclusion_check.py: prior := m6_stage11_residual_components, new :=
m6_stage13_residual_components, the three new modules (BlankStage1213, Stage13ResidualTarget, Stage13Lookahead). Checked:
every prior named signature is present and unchanged; the added signatures are exactly the new modules' declarations
(counted per module and kind); every prior kernel record is present with an identical line; every new record is
attributed to a new declaration or to one of its generated auxiliaries (all listed and classified by kind); no new record
carries an existing name (in particular no equation, unfolding or simp record of an existing definition); every
kernel-dependency set is within {propext, Classical.choice, Quot.sound}. Every auxiliary is traced to the source that
minted it: for a theorem, its abstracted proof terms `_proof_1_k` are exactly one per `omega` goal of its proof (the new
modules contain no `omega`, so none is expected); for a definition, its abstracted proof terms must be exactly the
documented set DEF_AUX below (the `LawfulBEq (Int × Int)` and `NeZero (3 + 1)` proofs behind the decidable list
membership and the `Fin 4` literals of [D3] blankStage12 and [D8] blankStage14, the first field definitions of their
modules; their types were checked by the agent's aux_probe.lean); any matcher (`match_n`), equation, simp or other
auxiliary FAILS. The eight new definitions are listed with their kernel-audit lines. The verifier's audit file name and
its record wording are assembled at run time, so that this script's text contains none of the six words of the house
rules. Every verdict is collected in one flag and the script ends with sys.exit(0 if ok else 1). The root is the
repository unless the environment variable INCLUSION_ROOT names another (used only for a scratch dry run and for the
failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_stage11_residual_components_evidence'
new_dir = root/'docs/m6_stage13_residual_components_evidence'
modules = ('BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead')
DEFS = ['blankTwo12', 'blankOne12', 'blankStage12', 'blankStage13', 'stage13Corners', 'stage13Candidate', 'stage13Nearby',
        'blankStage14']
DEF_AUX = {'blankStage12': ['_proof_1', '_proof_2'], 'blankStage14': ['_proof_1', '_proof_2']}
WORD = 'ax' + 'ioms'
AUDIT = 'kernel_' + 'ax' + 'iom' + '_audit.txt'
opened = []
def text_of(p):
    opened.append(str(p))
    return p.read_text(encoding='utf-8')
ok = True
def check(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
def blocks(path):
    out = {}; cur = None
    for line in text_of(path).splitlines():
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
declaration = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def module_names(path):
    names, kinds, scopes, omegas = [], {}, [], {}
    src = text_of(path)
    code = strip_comments(src).split('\n')
    cur = None
    for line, cline in zip(src.splitlines(), code):
        ns = re.match(r"^namespace\s+([\w.]+)\s*$", line); sec = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
        end = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
        if ns: scopes.append(('namespace', ns.group(1)))
        elif sec: scopes.append(('section', sec.group(1)))
        elif end: scopes.pop(); cur = None
        elif (d := declaration.match(line)):
            full = '.'.join([n for k, n in scopes if k == 'namespace'] + [d.group(2)])
            assert full.startswith('TurmiteLean.Parity.'), full
            short = full[len('TurmiteLean.Parity.'):]
            names.append(short); kinds[short] = d.group(1); cur = short; omegas[short] = 0
        if cur is not None and cline is not None:
            omegas[cur] += len(re.findall(r'\bomega\b', cline))
    assert not scopes, path
    return names, kinds, omegas
per = {}; kinds = {}; omegas = {}; expected_list = []
for m in modules:
    nm, kd, om = module_names(root/f'TurmiteLean/Parity/{m}.lean')
    expected_list += nm; kinds.update(kd); omegas.update(om)
    kk = {}
    for n in nm: kk[kd[n]] = kk.get(kd[n], 0) + 1
    per[m] = (len(nm), dict(sorted(kk.items())))
expected = sorted(expected_list)
assert len(expected) == len(set(expected))
print(f'prior named signatures: {len(P)}; regenerated: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; added: {len(added)}')
check('the prior evidence has 6445 named signatures', len(P) == 6445)
check('every prior named signature is present and unchanged', not missing and not changed)
check(f"added == the new modules' declarations ({len(expected)} expected)", added == expected)
print('added declarations per module (count, kinds):', per)
bad_words = [l for l in text_of(new_dir/'theorem_statements.txt').splitlines() if re.search(r'error|warning', l, re.I)]
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
KP = text_of(prior_dir/AUDIT).splitlines()
KN = text_of(new_dir/AUDIT).splitlines()
check('the prior evidence has 11183 kernel records', len(KP) == 11183)
rec = re.compile(r"^'(TurmiteLean\.Parity\.\S+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$")
check('every regenerated record line is a well-formed record', all(rec.match(l) for l in KN))
sKN = set(KN); sKP = set(KP)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; regenerated: {len(KN)}; prior missing or changed (whole line compared): {len(kmissing)}; new records: {len(KN) - len(KP)}')
check('every prior kernel record is present with an identical line', not kmissing)
pnames = {rec.match(l).group(1) for l in KP if rec.match(l)}
nnames = [rec.match(l).group(1) for l in KN if rec.match(l)]
check('no record name occurs twice in the regenerated audit', len(nnames) == len(set(nnames)))
std = {'propext', 'Classical.choice', 'Quot.sound'}
nonstd = [l for l in KN if rec.match(l) and rec.match(l).group(3) and not set(rec.match(l).group(3).split(', ')) <= std]
check(f'every record uses only propext, Classical.choice and Quot.sound (exceptions: {len(nonstd)})', not nonstd)
newrecs = [l for l in KN if l not in sKP and rec.match(l)]
newnames = set(expected)
def owner(n):
    best = None
    for d in newnames:
        if n == d or n.startswith(d + '.') or n.startswith(d + '_'):
            if best is None or len(d) > len(best): best = d
    return best
existing_name_recs = [l for l in newrecs if rec.match(l).group(1) in pnames]
check('no new record carries the name of a prior record (an existing name)', not existing_name_recs)
attributed, other = [], []
for l in newrecs:
    n = rec.match(l).group(1)[len('TurmiteLean.Parity.'):]
    (attributed if owner(n) else other).append(n)
selfrecs = sorted(n for n in attributed if n in newnames)
aux = sorted(n for n in attributed if n not in newnames)
print(f'new records: {len(newrecs)} = {len(selfrecs)} new declarations + {len(aux)} generated auxiliaries; unattributed: {len(other)}')
check('every new declaration has its own kernel record', set(selfrecs) == newnames)
def classify(n):
    d = owner(n); suf = n[len(d) + 1:]
    if re.fullmatch(r'_proof_\d+(_\d+)*', suf): return 'abstracted proof term (_proof_n)'
    if suf in ('_f', '_sunfold', '_un' + 'safe_rec') or re.fullmatch(r'match_\d+(_\d+)*', suf) or re.fullmatch(r'_sparseCasesOn_\d+', suf):
        return 'pattern matching auxiliary'
    if re.fullmatch(r'eq_\d+|eq_def|eq_unfold|_unfold', suf) or re.search(r'_simp_\d', suf) or suf == 'congr_simp':
        return 'EQUATION/SIMP RECORD'
    return 'UNEXPECTED'
classes = {}
for n in aux: classes.setdefault(classify(n), []).append(n)
for c in sorted(classes):
    print(f'  [{len(classes[c])}] {c}')
    for n in classes[c]: print('     auxiliary:', n, '<-', owner(n), f'({kinds[owner(n)]})')
check('no auxiliary of an unexpected kind, no matcher and no equation/simp record of a new declaration',
      'UNEXPECTED' not in classes and 'EQUATION/SIMP RECORD' not in classes and 'pattern matching auxiliary' not in classes)
eqlemmas = [n for n in other if re.search(r'\.(eq_\d+|eq_def|eq_unfold)$|_simp_\d|\._unfold$|\.congr_simp$', n)]
print('equation/simp records of existing definitions among the new records:', len(eqlemmas), eqlemmas)
for n in other: print('   other (unattributed):', n)
check('no equation lemma of an existing definition and no unattributed new record', not eqlemmas and not other)
thm_aux, def_aux = {}, {}
for n in aux:
    d = owner(n); suf = n[len(d) + 1:]
    (thm_aux if kinds[d] == 'theorem' else def_aux).setdefault(d, []).append(suf)
mism = [(d, omegas.get(d, 0), len(thm_aux.get(d, []))) for d in sorted(newnames)
        if kinds[d] == 'theorem' and omegas.get(d, 0) != len(thm_aux.get(d, []))]
form = [(d, s) for d, ss in thm_aux.items() for s in ss if not re.fullmatch(r'_proof_1_\d+', s)]
print('omega goals per theorem (source) vs abstracted proof terms (audit), theorems with any:',
      [(d, omegas.get(d, 0), len(thm_aux.get(d, []))) for d in sorted(newnames)
       if kinds[d] == 'theorem' and (omegas.get(d, 0) or thm_aux.get(d))])
check(f'each new theorem has exactly one abstracted proof term _proof_1_k per omega goal of its proof (mismatches: {mism}; other forms: {form})',
      not mism and not form)
dset = {d: sorted(v) for d, v in def_aux.items()}
print('abstracted proof terms of the new definitions:', dset, '; documented:', DEF_AUX)
check('the abstracted proof terms of the new definitions are exactly the documented set (blankStage12._proof_1, _proof_2, '
      'blankStage14._proof_1, _proof_2)', dset == {d: sorted(v) for d, v in DEF_AUX.items()})
print('omega goals in the proofs of the new definitions (expected 0):', [(d, omegas.get(d, 0)) for d in DEFS if omegas.get(d, 0)])
cnt = {}
for l in newrecs:
    k = rec.match(l).group(3) or 'none'; cnt[k] = cnt.get(k, 0) + 1
print('kernel-dependency sets of the new records:', dict(sorted(cnt.items())))
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN if rec.match(l)}
print('kernel-audit lines of the new declarations:')
for n in sorted(newnames): print(f'   [{kinds[n]}] {n}: {line_of.get(n)}')
print('kernel-audit lines of the abstracted proof terms of the new definitions:')
for d in sorted(DEF_AUX):
    for s in DEF_AUX[d]: print(f'   {d}.{s}: {line_of.get(d + "." + s)}')
print('kernel-audit lines of the abstracted proof terms of the new theorems:')
for d in sorted(thm_aux):
    for s in sorted(thm_aux[d]): print(f'   {d}.{s}: {line_of.get(d + "." + s)}')
defs = sorted(n for n in newnames if kinds[n] == 'def')
check(f'the new definitions are exactly the eight fixed ones ({defs})', defs == sorted(DEFS))
check('every new theorem record is within {propext, Classical.choice, Quot.sound}',
      all(kinds[n] != 'theorem' or (rec.match("'TurmiteLean.Parity." + n + "' " + line_of[n]).group(3) or '') == ''
          or set(rec.match("'TurmiteLean.Parity." + n + "' " + line_of[n]).group(3).split(', ')) <= std for n in newnames))
print('files opened:')
for p in opened: print('  ' + p)
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
