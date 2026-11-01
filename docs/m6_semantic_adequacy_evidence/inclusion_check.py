"""Inclusion checks of the m6-semantic-adequacy evidence against the m6-packet-existence evidence (reads repository
files only). Adapted from docs/m6_packet_existence_evidence/inclusion_check.py: prior := m6_packet_existence,
new := m6_semantic_adequacy, the three new modules; equation lemmas minted for existing definitions are listed
separately (expected: none)."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
prior_dir = root/'docs/m6_packet_existence_evidence'
new_dir = root/'docs/m6_semantic_adequacy_evidence'
modules = ('SemanticState', 'SemanticAdequacy', 'SemanticHorizon')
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
    names = []
    for path in paths:
        scopes = []
        for line in path.read_text(encoding='utf-8').splitlines():
            ns = re.match(r"^namespace\s+([\w.]+)\s*$", line); sec = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
            end = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
            if ns: scopes.append(('namespace', ns.group(1)))
            elif sec: scopes.append(('section', sec.group(1)))
            elif end: scopes.pop()
            elif (d := declaration.match(line)):
                names.append('.'.join([n for k, n in scopes if k == 'namespace'] + [d.group(1)]))
        assert not scopes, path
    return [n[len('TurmiteLean.Parity.'):] for n in names]
expected = sorted(module_names([root/f'TurmiteLean/Parity/{m}.lean' for m in modules]))
bad_words = [l for l in (new_dir/'theorem_statements.txt').read_text(encoding='utf-8').splitlines() if re.search(r'error|warning', l, re.I)]
print(f'prior named signatures: {len(P)}; regenerated: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; added: {len(added)}')
print('added == the new modules\' declarations:', added == expected, f'({len(expected)} expected)')
print('statement lines containing error/warning:', len(bad_words))
assert not missing and not changed and added == expected and not bad_words
# kernel records (record names may contain a prime, e.g. CompResult.ext': the name is matched up to "' " followed
# by the verdict, never with [^']+)
def recs(path): return path.read_text(encoding='utf-8').splitlines()
KP = recs(prior_dir/'kernel_axiom_audit.txt'); KN = recs(new_dir/'kernel_axiom_audit.txt')
assert all(l.startswith("'") for l in KN)
sKN = set(KN)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; regenerated: {len(KN)}; prior missing (record line, axiom list included): {len(kmissing)}; new records: {len(KN)-len(KP)}')
assert not kmissing
std = {'propext', 'Classical.choice', 'Quot.sound'}
rec = re.compile(r"^'(TurmiteLean\.Parity\.\S+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$")
for l in KN:
    m = rec.match(l)
    assert m, l
    used = set(m.group(3).split(', ')) if m.group(3) else set()
    assert used <= std, l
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
eqlemmas = [n for n in other if re.search(r'\.(eq_\d+|eq_def|eq_unfold)$', n)]
print(f'new records attributable to the new declarations (themselves or their auxiliaries): {len(attributed)} '
      f'({len(selfrecs)} the declarations themselves, {len(aux)} generated auxiliaries); other new records: {len(other)}')
print('every new declaration has its own kernel record:', set(selfrecs) == newnames)
for n in sorted(aux): print('   auxiliary:', n, '<-', owner(n))
print('equation lemmas of existing definitions among the new records:', len(eqlemmas))
for n in sorted(eqlemmas): print('   equation lemma:', n)
for n in sorted(other): print('   other:', n)
print('axiom sets of the new records:', cnt)
assert not other
print('ALL INCLUSION CHECKS PASSED')
