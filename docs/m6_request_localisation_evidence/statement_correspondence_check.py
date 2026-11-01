"""Textual correspondence checks of the m6-request-localisation statements (reads repository files only).

1. Printed statements (the regenerated docs/m6_request_localisation_evidence/theorem_statements.txt), whitespace
   normalised: each of the six blank-start theorems is its general theorem with the implicit binder {σ₀ : SymbolField}
   and the binder (hb : BlockAligned σ₀) removed and σ₀ := blank, hb := blank_blockAligned (the file prints fully
   qualified names, so the substitutions are made with the qualified names).
2. The same six correspondences on the module sources (the signature text, whitespace normalised).
3. Source: the request forms have the conclusions of their closure forms — verbatim for the facts quantified over
   the component, and with ctx.start := req.entry (normalise R o ctx.start := req.entry for no-E) where the request
   form is stated at the request's entry.
4. Source: the five-conjunct preservation conclusion is literally the same in preserved_of_untouchedDuring,
   traceD_closed_preserved, traceDX_input_preserved and ComponentCertificate.preserved; the five-conjunct walker
   conclusion likewise in walker_preserved_of_untouchedDuring, traceD_closed_preserved_actual,
   traceDX_input_preserved_actual and ComponentCertificate.walker.
5. Source: the fields of ComponentCertificate are the closure conclusions with ctx.start := p: same1/same2/same3 are the
   three conjuncts of traceD_closed_same_component; notLine is traceD_closed_not_meetsLine_later; untouched is the first
   conjunct of traceD_closed_untouched under the cell premise; cells is the conjunction of traceD_closed_cells and
   traceD_closed_not_gamma2 under the same premise.
6. Source: the semantic blank instances have the conclusions of the corresponding blank theorems, and their request
   premise is the blank premise with R := observeArcs blank i, o := actualRotorOracle blank blank_blockAligned i
   (observeArcs blank i) (and ov := actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase for the
   visitedness instance)."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8')
        for m in ('RequestClosure', 'RequestPersistence', 'RequestLocalisation', 'RequestInstances')}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
ok = True
def report(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
# ---- printed statements
def blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :(.*)$', line)
        if m and not line.startswith(' '):
            cur = m.group(1); out[cur] = [m.group(2)]
        else:
            out[cur].append(line)
    return {k: norm(' '.join(v)) for k, v in out.items()}
P = blocks(root/'docs/m6_request_localisation_evidence/theorem_statements.txt')
pairs = [('blank_traceDX_input_certificate', 'traceDX_input_certificate'),
         ('blank_traceDX_input_walker', 'traceDX_input_walker'),
         ('blank_traceDX_input_walker_visited', 'traceDX_input_walker_visited'),
         ('blank_foldDX_request_origin', 'foldDX_request_origin'),
         ('blank_scheduleD_request_certificate', 'scheduleD_request_certificate'),
         ('blank_compressed_representative_certificate', 'compressed_representative_certificate')]
def blankify_printed(t):
    # the statements file prints fully qualified names (#check runs outside the namespace)
    imp, hbb = '{σ₀ : TurmiteLean.Parity.SymbolField} ', '(hb : TurmiteLean.Parity.BlockAligned σ₀) '
    assert t.count(imp) == 1 and t.count(hbb) == 1, t[:200]
    t = t.replace(imp, '').replace(hbb, '')
    t = t.replace('σ₀', 'TurmiteLean.Parity.blank')
    return re.sub(r'\bhb\b', 'TurmiteLean.Parity.blank_blockAligned', t)
print('1. printed statements (theorem_statements.txt), whitespace normalised:')
for b, g in pairs:
    report(f'{b} == {g} with {{σ₀ : SymbolField}} and (hb : BlockAligned σ₀) removed, σ₀ := blank, hb := blank_blockAligned '
           f'({len(P[g])} / {len(P[b])} characters)', P[b] == blankify_printed(P[g]))
# ---- source signatures
def signature(name):
    """The source signature text of `theorem name` up to its ':=' / 'where' at bracket depth 0."""
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'(?=[\s(\[{])', src)
    assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = src[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and src.startswith(':=', j): return norm(src[i:j])
        elif depth == 0 and src.startswith(' where\n', j): return norm(src[i:j])
        j += 1
def split(sig):
    """(binders, conclusion): the conclusion follows the first ':' at bracket depth 0."""
    depth = 0
    for j, ch in enumerate(sig):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif ch == ':' and depth == 0: return norm(sig[:j]), norm(sig[j + 1:])
    raise ValueError(sig)
def blankify_source(t):
    assert t.count('(hb : BlockAligned σ₀) ') == 1, t[:200]
    t = t.replace('(hb : BlockAligned σ₀) ', '').replace('σ₀', 'blank')
    return re.sub(r'\bhb\b', 'blank_blockAligned', t)
print('2. the same six correspondences on the module sources:')
for b, g in pairs:
    report(f'source signature of {b} == that of {g} with (hb : BlockAligned σ₀) removed, σ₀ := blank, hb := blank_blockAligned',
           signature(b) == blankify_source(signature(g)))
print('3. request forms against closure forms (conclusions):')
same_concl = ['certifies', 'miss', 'stored', 'cells', 'visited', 'decision_arc', 'not_onMirrorLine', 'not_gamma2',
              'untouched', 'preserved', 'preserved_actual']
for s in same_concl:
    c1 = split(signature('traceD_closed_' + s))[1]; c2 = split(signature('traceDX_input_' + s))[1]
    report(f'traceDX_input_{s} has the conclusion of traceD_closed_{s}', c1 == c2)
for s, rep in [('no_role_arc', ('ctx.start', 'req.entry')), ('component_persists', ('ctx.start', 'req.entry')),
               ('not_onGamma', ('ctx.start', 'req.entry')), ('not_meetsLine_later', ('ctx.start', 'req.entry')),
               ('no_E', ('normalise R o ctx.start', 'req.entry'))]:
    c1 = split(signature('traceD_closed_' + s))[1]; c2 = split(signature('traceDX_input_' + s))[1]
    report(f'traceDX_input_{s} has the conclusion of traceD_closed_{s} with {rep[0]} := {rep[1]}', c1.replace(*rep) == c2)
# premises at the request's entry: the component premise of the request forms is the closure one with ctx.start := req.entry
def binders(b):
    """The top-level binder groups of a binder string, by bracket depth."""
    out = []; depth = 0; start = None
    for j, ch in enumerate(b):
        if ch in '([{⟨':
            if depth == 0: start = j
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
            if depth == 0: out.append(b[start:j + 1])
    return out
def component_premises(b):
    return [g for g in binders(b) if 'CurveConnected' in g]
for s in ['certifies', 'miss', 'stored', 'cells', 'visited', 'decision_arc', 'not_onMirrorLine', 'not_gamma2',
          'untouched', 'preserved', 'preserved_actual', 'no_E']:
    b1 = split(signature('traceD_closed_' + s))[0]; b2 = split(signature('traceDX_input_' + s))[0]
    p1 = component_premises(b1); p2 = component_premises(b2)
    report(f'traceDX_input_{s}: component premise {[g.split(" :")[0][1:] for g in p2]} is that of traceD_closed_{s} '
           f'with ctx.start := req.entry', len(p1) == 1 and len(p2) == 1 and p1[0].replace('ctx.start', 'req.entry') == p2[0])
print('4. shared preservation conclusions:')
stage = ['preserved_of_untouchedDuring', 'traceD_closed_preserved', 'traceDX_input_preserved']
walk = ['walker_preserved_of_untouchedDuring', 'traceD_closed_preserved_actual', 'traceDX_input_preserved_actual']
cs = [split(signature(n))[1] for n in stage]
cert_ns = mods['RequestLocalisation']
def cert_signature(name):
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'(?=[\s(\[{])', cert_ns); assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = cert_ns[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and cert_ns.startswith(':=', j): return norm(cert_ns[i:j])
        j += 1
cs.append(split(cert_signature('preserved'))[1])
report(f'the five-conjunct stage conclusion is identical in {stage + ["ComponentCertificate.preserved"]} '
       f'({cs[0].count(" ∧ ")} conjunction symbols at all levels)', len(set(cs)) == 1)
cw = [split(signature(n))[1] for n in walk] + [split(cert_signature('walker'))[1]]
report(f'the five-conjunct walker conclusion is identical in {walk + ["ComponentCertificate.walker"]}', len(set(cw)) == 1)
print('5. the fields of ComponentCertificate against the closure conclusions (ctx.start := p):')
sm = re.search(r'structure ComponentCertificate .*? : Prop where\n(.*?)\n\nnamespace ComponentCertificate', cert_ns, re.S)
body = re.sub(r'/--.*?-/', '', sm.group(1), flags=re.S)
fields = dict((k, norm(v)) for k, v in re.findall(r'(?m)^  (\w+) : (.*?)(?=^  \w+ : |\Z)', body + '\n', re.S))
report(f'fields, in order: {list(fields)}', list(fields) == ['cells', 'untouched', 'same1', 'same2', 'same3', 'notGamma', 'notLine'])
sc = split(signature('traceD_closed_same_component'))[1]
parts = [norm(x) for x in re.findall(r'\((∀ q, .*?)\)(?: ∧|$)', sc)]
report('same1, same2, same3 are the three conjuncts of traceD_closed_same_component with ctx.start := p',
       [p.replace('ctx.start', 'p') for p in parts] == [fields['same1'], fields['same2'], fields['same3']])
nl = split(signature('traceD_closed_not_meetsLine_later'))[1]
report('notLine is the conclusion of traceD_closed_not_meetsLine_later with ctx.start := p', nl.replace('ctx.start', 'p') == fields['notLine'])
prem = '∀ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ → '
un = split(signature('traceD_closed_untouched'))[1].split(' ∧ ∀ k, k < 3')[0]
report('untouched is the first conjunct of traceD_closed_untouched under the cell premise', fields['untouched'] == prem + un)
ce = split(signature('traceD_closed_cells'))[1]; g2 = split(signature('traceD_closed_not_gamma2'))[1]
report('cells is traceD_closed_cells ∧ traceD_closed_not_gamma2 under the cell premise', fields['cells'] == prem + ce + ' ∧ ' + g2)
print('6. the semantic blank instances:')
inst = mods['RequestInstances']
def isig(name):
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'(?=[\s(\[{])', inst); assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = inst[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and inst.startswith(':=', j): return norm(inst[i:j])
        j += 1
Rs, Os = '(observeArcs blank i)', '(actualRotorOracle blank blank_blockAligned i (observeArcs blank i))'
Vs = '(actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase)'
for sem, bl, ovsub in [('blank_semantic_request_certificate', 'blank_traceDX_input_certificate', False),
                       ('blank_semantic_request_walker', 'blank_traceDX_input_walker', False),
                       ('blank_semantic_request_visited', 'blank_traceDX_input_walker_visited', True)]:
    sb, scn = split(isig(sem)); bb, bcn = split(signature(bl))
    hin_b = re.search(r'\(hin : \(traceDX R o ov a ctx c fuel\)\.input = some \(req, v\)\)', bb).group(0)
    hin_s = re.search(r'\(hin : \(traceDX .*?\)\.input = some \(req, v\)\)', sb).group(0)
    target = hin_b.replace('traceDX R o ov', f'traceDX {Rs} {Os} ' + (Vs if ovsub else 'ov'))
    report(f'{sem}: conclusion == that of {bl}', scn == bcn)
    report(f'{sem}: request premise == that of {bl} with R, o{", ov" if ovsub else ""} substituted', norm(hin_s) == norm(target))
assert ok
print('STATEMENT CORRESPONDENCE CHECK PASSED')
