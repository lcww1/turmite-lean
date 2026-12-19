#!/usr/bin/env python3
"""Emit independent kernel jobs and a balanced proof joining all their endpoints."""
from pathlib import Path

base = Path('TurmiteLean/Highways/SingleRight')
dest = base / 'AffineReplay'
dest.mkdir(exist_ok=True)
total = 68214400
stride = 983040
names = []
imports = []
for i, start in enumerate(range(0, total, stride)):
    part = f'Part{i:02}'
    name = f'srAffine{i:02}'
    path = f'.lake/affine-input/{i}.txt' if i else ''
    size = min(stride, total - start)
    imports.append(f'import TurmiteLean.Highways.SingleRight.AffineReplay.{part}')
    names.append(name)
    text = f'''import TurmiteLean.Highways.SingleRight.AffineChunks

/- Complete symbolic grid from {start} through {start+size} completed right turns. -/
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#affine_part {name} "{path}" 2048 {size}
'''
    (dest / f'{part}.lean').write_text(text)


def joined(ns):
    if len(ns) == 1:
        return ns[0]
    k = len(ns)//2
    return '(Affine.chain ' + joined(ns[:k]) + ' ' + joined(ns[k:]) + ')'

(base/'BlankTail.lean').write_text('import TurmiteLean.Highways.SingleRight.AffineObserve\n' +
    '\n'.join(imports) + f'''

/-! One joint derivation from the all-zero tape. The 70 input states are
checked for full equality at every join, including all unobserved cells. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tailCertificate : Compression.TailCertificate := by
  have joined := {joined(names)}
  exact Affine.confirm joined (by decide +kernel)

theorem large (k : Nat) :
    Highway (fun i => orbit (word (688+k)) (47448890655 + 68768320*k + i))
      (56*(690+k)-52) (-2,-2) :=
  Compression.tail tailCertificate k

theorem from690 (n : Nat) (hn : 690 ≤ n) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 690+k-2 = 688+k by omega]
  exact ⟨_,_,large k⟩

end TurmiteLean.Highways.SingleRight.Blank
''')
