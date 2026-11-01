"""Textual correspondence of the six requirements with the reviewed StageCompleteAt (reads repository files only).

The statement of `sufficientInputs_spec` must be, up to whitespace, the inner conjunction of `StageCompleteAt`
(IterationCompletion.lean) with every `s.` replaced by `(sufficientInputs σ₀ hb j h).`; the body of
`exists_sufficientInputs` must be that inner conjunction verbatim (same variable `s`)."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
ic = (root/'TurmiteLean/Parity/IterationCompletion.lean').read_text(encoding='utf-8')
pe = (root/'TurmiteLean/Parity/PacketExistence.lean').read_text(encoding='utf-8')
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
m = re.search(r"def StageCompleteAt .*?∀ s : StageInputs h\.state h\.presentation h\.rotor h\.vis, pk = s\.toPacket →\n(.*?)\n\n/--", ic, re.S)
inner = norm(m.group(1))
m2 = re.search(r"theorem sufficientInputs_spec \(σ₀ : SymbolField\) \(hb : BlockAligned σ₀\) \(j : Nat\) \(h : Handoff\) :\n(.*?) :=\n", pe, re.S)
spec = norm(m2.group(1))
m3 = re.search(r"theorem exists_sufficientInputs .*?∃ s : StageInputs h\.state h\.presentation h\.rotor h\.vis,\n(.*?) :=\n", pe, re.S)
ex = norm(m3.group(1))
print(f'StageCompleteAt inner conjunction: {len(inner)} characters, {inner.count(" ∧ ")} conjunction symbols (six conjuncts)')
ok1 = spec == re.sub(r'\bs\.', '(sufficientInputs σ₀ hb j h).', inner)
ok2 = ex == inner
print('sufficientInputs_spec == inner conjunction with s := sufficientInputs σ₀ hb j h:', ok1)
print('exists_sufficientInputs body == inner conjunction (variable s):', ok2)
assert ok1 and ok2
print('STATEMENT CORRESPONDENCE CHECK PASSED')
