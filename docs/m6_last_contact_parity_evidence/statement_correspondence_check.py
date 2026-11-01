"""Textual correspondence checks of the m6-last-contact-parity statements (reads repository files only).

1. Printed statements (the regenerated docs/m6_last_contact_parity_evidence/theorem_statements.txt), whitespace
   normalised: each of the four blank-start theorems is its general theorem with the implicit binder
   {σ₀ : SymbolField} and the binder (hb : BlockAligned σ₀) removed and σ₀ := blank, hb := blank_blockAligned (the file
   prints fully qualified names, so the substitutions are made with the qualified names; a binder group consisting
   of hb alone, "∀ (hb : …), ", is removed as a whole).
2. The same four correspondences on the module sources (the signature text, whitespace normalised).
3. The semantic blank instances: their conclusions are those of the corresponding blank theorems (sources and printed
   statements), their request premise is the blank premise with R := observeArcs blank i,
   o := actualRotorOracle blank blank_blockAligned i (observeArcs blank i) and
   ov := actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase, and no binder of theirs mentions
   RealisesArcs, RotorOracleCorrect or VisOracleCorrect (the emitted request is the only hypothesis, with hi and hv
   for the decision form).
4. The two `if`-formulas of the commission appear literally in the sources (normalisation: whitespace collapsed,
   "⟨w, s⟩" read as "⟨w,s⟩", "(j + 1)" as "(j+1)", the final period of the commission's display dropped): the
   conclusions of Certificate.lapLabels_gammaCell and historyParity_succ_gammaCell, and the body of contactValue and
   the right-hand side of contactValue_eq (the commission's second right-hand side).
5. The request forms against the certificate forms (sources): traceDX_input_lastContact's conclusion is the
   conclusion of exists_lastContact_value with p := req.entry, conjoined with the conclusion of
   ComponentCertificate.lastContact_historyParity_later with p := req.entry; scheduleD_request_lastContact has exactly
   the conclusion of traceDX_input_lastContact; compressed_representative_lastContact has it with req.entry := the
   representative entry (and the bound k renamed n); traceDX_input_start_lastContact has it with
   req.entry := ctx.start plus the conjunct LastContact σ₀ i req.entry j; the last conjunct of
   traceDX_input_decisionParity is the reviewed ValidContext.decisionParity_eq's conclusion with
   historyParity σ₀ hb i ctx.start := contactValue σ₀ j w s, and `bitOf` occurs exactly once in each printed
   decision statement; the equating corollaries end with the stated equalities and carry their correctness premise.
6. Hypothesis discipline (binder groups of the sources): VisOracleCorrect exactly in the request, schedule,
   compressed and decision theorems and their blank forms; ValidContext and "% 2 = 1" exactly in the three decision
   theorems; ReflInvariant, CurveCache.Sound, AnswerCorrect and any budget or adequacy premise in no binder;
   AnswersCorrectOn, VecCorrect and CompCorrect only in the three equating corollaries; no oddness premise on j."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
modules = ('ContactIndex', 'ContactPersistence', 'ContactParity', 'ContactRequests')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
anchor_src = (root/'TurmiteLean/Parity/DecisionAnchor.lean').read_text(encoding='utf-8')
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
P = blocks(root/'docs/m6_last_contact_parity_evidence/theorem_statements.txt')
pairs = [('blank_traceDX_input_lastContact', 'traceDX_input_lastContact'),
         ('blank_traceDX_input_decisionParity', 'traceDX_input_decisionParity'),
         ('blank_scheduleD_request_lastContact', 'scheduleD_request_lastContact'),
         ('blank_compressed_representative_lastContact', 'compressed_representative_lastContact')]
def blankify_printed(t):
    imp = '{σ₀ : TurmiteLean.Parity.SymbolField} '
    alone, grouped = '∀ (hb : TurmiteLean.Parity.BlockAligned σ₀), ', '(hb : TurmiteLean.Parity.BlockAligned σ₀) '
    assert t.count(imp) == 1, t[:200]
    t = t.replace(imp, '')
    if t.count(alone) == 1:
        t = t.replace(alone, '')
    else:
        assert t.count(grouped) == 1, t[:300]
        t = t.replace(grouped, '')
    t = t.replace('σ₀', 'TurmiteLean.Parity.blank')
    return re.sub(r'\bhb\b', 'TurmiteLean.Parity.blank_blockAligned', t)
print('1. printed statements (theorem_statements.txt), whitespace normalised:')
for b, g in pairs:
    report(f'{b} == {g} with {{σ₀ : SymbolField}} and (hb : BlockAligned σ₀) removed, σ₀ := blank, '
           f'hb := blank_blockAligned ({len(P[g])} / {len(P[b])} characters)', P[b] == blankify_printed(P[g]))
# ---- source signatures
def signature_in(text, name, keyword='theorem'):
    """The source signature text of `keyword name` up to its ':=' / 'where' at bracket depth 0."""
    m = re.search(r'(?m)^' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{])', text)
    assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = text[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and text.startswith(':=', j): return norm(text[i:j]), j
        elif depth == 0 and text.startswith(' where\n', j): return norm(text[i:j]), j
        j += 1
def signature(name, keyword='theorem'):
    return signature_in(src, name, keyword)[0]
def split(sig):
    """(binders, conclusion): the conclusion follows the first ':' at bracket depth 0."""
    depth = 0
    for j, ch in enumerate(sig):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif ch == ':' and depth == 0: return norm(sig[:j]), norm(sig[j + 1:])
    raise ValueError(sig)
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
def blankify_source(t):
    assert t.count('(hb : BlockAligned σ₀) ') == 1, t[:200]
    t = t.replace('(hb : BlockAligned σ₀) ', '').replace('σ₀', 'blank')
    return re.sub(r'\bhb\b', 'blank_blockAligned', t)
print('2. the same four correspondences on the module sources:')
for b, g in pairs:
    report(f'source signature of {b} == that of {g} with (hb : BlockAligned σ₀) removed, σ₀ := blank, '
           f'hb := blank_blockAligned', signature(b) == blankify_source(signature(g)))
print('3. the semantic blank instances:')
R_sem = 'observeArcs blank i'
o_sem = 'actualRotorOracle blank blank_blockAligned i (observeArcs blank i)'
ov_sem = 'actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase'
for sem, bl in [('blank_semantic_request_lastContact', 'blank_traceDX_input_lastContact'),
                ('blank_semantic_request_decisionParity', 'blank_traceDX_input_decisionParity')]:
    sb, sc = split(signature(sem)); bb, bc = split(signature(bl))
    report(f'{sem} has the conclusion of {bl} (source)', sc == bc)
    hin_s = [g for g in binders(sb) if g.startswith('(hin :')]; hin_b = [g for g in binders(bb) if g.startswith('(hin :')]
    expect = hin_b[0].replace('traceDX R o ov ', f'traceDX ({R_sem}) ({o_sem}) ({ov_sem}) ')
    report(f'{sem}: its request premise is that of {bl} with R, o, ov := the semantic record and the actual oracles',
           len(hin_s) == 1 and len(hin_b) == 1 and norm(hin_s[0]) == norm(expect))
    bad = [g for g in binders(sb) if re.search(r'RealisesArcs|RotorOracleCorrect|VisOracleCorrect', g)]
    report(f'{sem}: no binder mentions RealisesArcs, RotorOracleCorrect or VisOracleCorrect', not bad)
    extra = sorted(re.match(r'^\((\w+)', g).group(1) for g in binders(sb) if g.startswith('(h') and not g.startswith('(hin :'))
    allowed = {'blank_semantic_request_lastContact': [], 'blank_semantic_request_decisionParity': ['hi', 'hv']}[sem]
    report(f'{sem}: hypotheses besides the request: {extra} (expected {allowed})', extra == allowed)
    pc_s = P[sem].split('= some (req, v) →')[-1]; pc_b = P[bl].split('= some (req, v) →')[-1]
    report(f'{sem}: printed conclusion (after the request premise) == that of {bl}', norm(pc_s) == norm(pc_b))
print('4. the commission\'s if-formulas, literally:')
verbatim = (root/'docs/m6_last_contact_parity_instruction_verbatim.md').read_text(encoding='utf-8')
def cnorm(t):
    t = norm(t).replace('⟨w, s⟩', '⟨w,s⟩').replace('(j + 1)', '(j+1)')
    return t[:-1] if t.endswith('.') else t
f1 = re.search(r'\n  (lapLabels σ C\.τ ⟨w,s⟩ =\n(?:    .*\n)+?    else o\.)\n', verbatim)
f2 = re.search(r'\n  (historyParity σ₀ hb \(j\+1\) ⟨w,s⟩ =\n(?:    .*\n)+?    else natParity j\.)\n', verbatim)
report('the two displayed formulas found in the verbatim commission record', f1 is not None and f2 is not None)
F1, F2 = cnorm(f1.group(1)), cnorm(f2.group(1))
print('      commission formula 1:', F1)
print('      commission formula 2:', F2)
c1 = cnorm(split(signature('lapLabels_gammaCell'))[1])
c2 = cnorm(split(signature('historyParity_succ_gammaCell'))[1])
report('Certificate.lapLabels_gammaCell\'s conclusion is commission formula 1', c1 == F1)
report('historyParity_succ_gammaCell\'s conclusion is commission formula 2', c2 == F2)
rhs2 = F2.split(' = ', 1)[1]
body_start = signature_in(src, 'contactValue', 'noncomputable def')[1]
body = cnorm(src[body_start + 2: src.index('\n\n', body_start)])
report('the body of contactValue is the right-hand side of commission formula 2', body == rhs2)
ce = cnorm(split(signature('contactValue_eq'))[1])
report('contactValue_eq: contactValue σ₀ j w s = the right-hand side of commission formula 2',
       ce == 'contactValue σ₀ j w s = ' + rhs2)
print('5. request forms against certificate forms (sources):')
concl = lambda n: split(signature(n))[1]
sub_p = lambda t, e: re.sub(r'\bp\b', e, t)
req_c = concl('traceDX_input_lastContact')
exp_c = sub_p(concl('exists_lastContact_value'), 'req.entry') + ' ∧ ' + \
    sub_p(concl('ComponentCertificate.lastContact_historyParity_later'), 'req.entry')
report('traceDX_input_lastContact: conclusion == exists_lastContact_value [p := req.entry] ∧ '
       'ComponentCertificate.lastContact_historyParity_later [p := req.entry]', req_c == exp_c)
report('scheduleD_request_lastContact has exactly the conclusion of traceDX_input_lastContact',
       concl('scheduleD_request_lastContact') == req_c)
rep_entry = norm("((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]' "
                 "(repFin (scheduleD R o ov items) k).2).entry")
exp_comp = req_c.replace('∀ k, k ≤ 3 → historyParity σ₀ hb (i + k)', '∀ n, n ≤ 3 → historyParity σ₀ hb (i + n)') \
    .replace('req.entry', rep_entry)
report('compressed_representative_lastContact: the request conclusion with req.entry := the representative entry '
       '(bound k renamed n)', concl('compressed_representative_lastContact') == exp_comp)
st = concl('traceDX_input_start_lastContact')
report('traceDX_input_start_lastContact: the request conclusion with req.entry := ctx.start, plus the conjunct '
       'LastContact σ₀ i req.entry j',
       st.replace('LastContact σ₀ i ctx.start j ∧ LastContact σ₀ i req.entry j ∧', 'LastContact σ₀ i ctx.start j ∧')
       == req_c.replace('req.entry', 'ctx.start'))
dec = concl('traceDX_input_decisionParity')
dpe = split(signature_in(anchor_src, 'decisionParity_eq')[0])[1]
report('the reviewed ValidContext.decisionParity_eq reads "decisionParity σ₀ i ctx = '
       'ctx.kind.bitOf (historyParity σ₀ hb i ctx.start)"',
       dpe == 'decisionParity σ₀ i ctx = ctx.kind.bitOf (historyParity σ₀ hb i ctx.start)')
report('traceDX_input_decisionParity ends with decisionParity_eq\'s conclusion with '
       'historyParity σ₀ hb i ctx.start := contactValue σ₀ j w s',
       dec.endswith(' ∧ ' + dpe.replace('historyParity σ₀ hb i ctx.start', 'contactValue σ₀ j w s')))
for n in ('traceDX_input_decisionParity', 'blank_traceDX_input_decisionParity', 'blank_semantic_request_decisionParity'):
    report(f'{n}: bitOf occurs exactly once in the printed statement (and once in the source signature)',
           P[n].count('bitOf') == 1 and signature(n).count('bitOf') == 1)
for n, tail, prem in [('answerCorrect_iff_contactValue', 'AnswerCorrect σ₀ hb i req v ↔ v = contactValue σ₀ j w s', None),
                      ('traceDX_input_answer_correct_iff', '(AnswerCorrect σ₀ hb i req v ↔ v = contactValue σ₀ j w s)', None),
                      ('scheduleD_answersCorrectOn_value', 'a req = contactValue σ₀ j w s',
                       '(ha : AnswersCorrectOn σ₀ hb i a (scheduleD R o ov items))'),
                      ('scheduleD_vecCorrect_value', 'vec a = contactValue σ₀ j w s',
                       '(hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec)'),
                      ('compCorrect_value', 'w k = contactValue σ₀ j y s',
                       '(hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)')]:
    b, c = split(signature(n))
    report(f'{n}: conclusion ends with "{tail}"' + (f' and carries the premise {prem}' if prem else ''),
           c.endswith(tail) and (prem is None or prem in binders(b)))
print('6. hypothesis discipline (binder groups of the sources):')
names = []
for m, text in mods.items():
    for mm in re.finditer(r'(?m)^theorem (\S+)', text): names.append(mm.group(1))
def groups(n): return binders(split(signature(n))[0])
def having(pattern):
    return sorted(n for n in names if any(re.search(pattern, g) for g in groups(n)))
vis_expected = sorted(['traceDX_input_lastContact', 'traceDX_input_lastContact_unique', 'traceDX_input_start_lastContact',
                       'traceDX_input_answer_correct_iff', 'scheduleD_request_lastContact',
                       'scheduleD_answersCorrectOn_value', 'scheduleD_vecCorrect_value',
                       'compressed_representative_lastContact', 'compCorrect_value', 'traceDX_input_decisionParity',
                       'blank_traceDX_input_lastContact', 'blank_traceDX_input_decisionParity',
                       'blank_scheduleD_request_lastContact', 'blank_compressed_representative_lastContact'])
dec_expected = sorted(['traceDX_input_decisionParity', 'blank_traceDX_input_decisionParity',
                       'blank_semantic_request_decisionParity'])
report(f'VisOracleCorrect (hov) occurs in a binder of exactly {len(vis_expected)} theorems: the request, schedule, '
       f'compressed and decision theorems and their blank forms', having(r'VisOracleCorrect') == vis_expected)
report('ValidContext occurs in a binder exactly in the three decision theorems', having(r'ValidContext') == dec_expected)
report('"% 2 = 1" occurs in a binder exactly in the three decision theorems, always as i % 2 = 1',
       having(r'% 2 = 1') == dec_expected and all(re.search(r'\(hi : i % 2 = 1\)', ' '.join(groups(n))) for n in dec_expected))
report('no binder mentions ReflInvariant, Sound, AnswerCorrect, Adequate or Budget',
       having(r'ReflInvariant|\bSound\b|\bAnswerCorrect\b|Adequate|Budget') == [])
report('AnswersCorrectOn / VecCorrect / CompCorrect occur in binders only in the three equating corollaries',
       having(r'AnswersCorrectOn') == ['scheduleD_answersCorrectOn_value'] and
       having(r'\bVecCorrect\b') == ['scheduleD_vecCorrect_value'] and
       having(r'\bCompCorrect\b') == ['compCorrect_value'])
report('no binder states the parity of the contact index (no "j % 2")', having(r'\bj % 2') == [])
print('statement correspondence checks', 'PASSED' if ok else 'FAILED')
raise SystemExit(0 if ok else 1)
