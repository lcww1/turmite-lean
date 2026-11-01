"""Textual correspondence checks of the m6-semantic-adequacy statements (reads repository files only).

1. The body of `ActualAt` is, up to whitespace, the statement of the reviewed `observeArcs_actual` (StoredArcs.lean)
   with `(observeArcs σ₀ i)` replaced by `R` and the index `i` by `j`.
2. The body of `exists_semantic_finite_horizon` after `∃ h₀ : Handoff,` is the statement of `semantic_finite_horizon`
   with `(semanticHandoff σ₀ hb i)` replaced by `h₀`.
3. The statement of `blank_finite_horizon_semanticHandoff` is that of `semantic_finite_horizon`, and the statement of
   `blank_finite_horizon` that of `exists_semantic_finite_horizon`, with σ₀ := blank, hb := blank_blockAligned,
   i := 1."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
sa = (root/'TurmiteLean/Parity/StoredArcs.lean').read_text(encoding='utf-8')
ad = (root/'TurmiteLean/Parity/SemanticAdequacy.lean').read_text(encoding='utf-8')
hz = (root/'TurmiteLean/Parity/SemanticHorizon.lean').read_text(encoding='utf-8')
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
def grab(pattern, text):
    m = re.search(pattern, text, re.S)
    assert m, pattern
    return norm(m.group(1))
ok = True
# 1. ActualAt against observeArcs_actual
oa = grab(r"theorem observeArcs_actual \(σ₀ : SymbolField\) \(hb : BlockAligned σ₀\) \(i : Nat\) :\n(.*?) := by\n", sa)
aa = grab(r"def ActualAt \(σ₀ : SymbolField\) \(hb : BlockAligned σ₀\) \(j : Nat\) \(R : StoredArcState\) : Prop :=\n(.*?)\n\n/--", ad)
oa_sub = re.sub(r'\bi\b', 'j', oa.replace('(observeArcs σ₀ i)', 'R'))
c1 = (oa_sub == aa)
print(f'1. observeArcs_actual statement: {len(oa)} characters, {oa.count(" ∧ ")} conjunction symbols (ten conjuncts); '
      f'ActualAt body == it with (observeArcs σ₀ i) := R, i := j: {c1}')
ok &= c1
# 2. existential form against the fixed form
fixed = grab(r"theorem semantic_finite_horizon \{σ₀ : SymbolField\}.*?\(hi : i % 2 = 1\) :\n(.*?) := by\n", hz)
exist = grab(r"theorem exists_semantic_finite_horizon \{σ₀ : SymbolField\}.*?\(hi : i % 2 = 1\) :\n(.*?) :=\n", hz)
prefix = '∃ h₀ : Handoff, '
c2 = exist.startswith(prefix) and exist[len(prefix):] == fixed.replace('(semanticHandoff σ₀ hb i)', 'h₀')
print(f'2. semantic_finite_horizon statement: {len(fixed)} characters, {fixed.count(" ∧ ")} conjunction symbols (two top-level conjuncts and sixteen under ∀ n, ∃ pks); '
      f'exists_semantic_finite_horizon == ∃ h₀ : Handoff, (it with (semanticHandoff σ₀ hb i) := h₀): {c2}')
ok &= c2
# 3. blank instances
def blankify(t):
    t = t.replace('σ₀', 'blank')
    t = re.sub(r'\bhb\b', 'blank_blockAligned', t)
    return re.sub(r'\bi\b', '1', t)
bfixed = grab(r"theorem blank_finite_horizon_semanticHandoff :\n(.*?) :=\n", hz)
bexist = grab(r"theorem blank_finite_horizon :\n(.*?) :=\n", hz)
c3 = bfixed == blankify(fixed)
c4 = bexist == blankify(exist)
print(f'3. blank_finite_horizon_semanticHandoff == semantic_finite_horizon with σ₀ := blank, hb := blank_blockAligned, i := 1: {c3}')
print(f'4. blank_finite_horizon == exists_semantic_finite_horizon with σ₀ := blank, hb := blank_blockAligned, i := 1: {c4}')
ok &= c3 and c4
assert ok
print('STATEMENT CORRESPONDENCE CHECK PASSED')
