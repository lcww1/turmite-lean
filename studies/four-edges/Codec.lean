import Direct

/- The packed update is checked exhaustively over one byte and both
parities. Array indices and coordinate changes use exact natural bounds. -/
namespace TurmiteLean.Highways.Islands.Edge.Direct

private def readPart (b r : UInt8) : UInt8 := (b >>> (r*4)) % 16
private def bumpPart (b r : UInt8) :=
  let c := readPart b r
  b ^^^ ((c ^^^ ((c+1)%16)) <<< (r*4))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem digits : ∀ (v : Fin 256) (r s : Fin 2),
    let b := v.val.toUInt8
    readPart (bumpPart b r.val.toUInt8) s.val.toUInt8 =
      if r.val=s.val then (readPart b r.val.toUInt8 + 1)%16 else readPart b s.val.toUInt8 := by
  decide +kernel

private theorem parity (x : UInt64) : x.toUInt8 % 2 = (x.toNat%2).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8_eq]
  omega

theorem digits_ok (b : UInt8) (x y : UInt64) :
    nib (writeNib b (nib b x) x) y =
      if x.toNat%2=y.toNat%2 then (nib b x+1)%16 else nib b y := by
  have h := digits ⟨b.toNat,b.toNat_lt⟩ ⟨x.toNat%2,by omega⟩ ⟨y.toNat%2,by omega⟩
  simp only [Nat.toUInt8_eq,UInt8.ofNat_toNat] at h
  unfold writeNib nib
  rw [parity,parity]
  exact h

theorem nib_lt (b : UInt8) (x : UInt64) : (nib b x).toNat < 16 := by
  unfold nib
  rw [UInt8.toNat_mod]
  exact Nat.mod_lt _ (by decide)

theorem nib_zero (x : UInt64) : nib 0 x = 0 := by
  unfold nib
  rw [parity]
  have : x.toNat%2=0 ∨ x.toNat%2=1 := by omega
  rcases this with a|a <;> rw [a] <;> rfl

private theorem directions : ∀ (c : Fin 16) (d : Fin 4),
    let t := turn c.val.toUInt8 d.val.toUInt8
    t.toNat < 4 ∧
    ((c.val.toUInt8 + 1)%16).toNat = (move c.val (aim d.val.toUInt8)).1 ∧
    aim t = (move c.val (aim d.val.toUInt8)).2 := by
  decide +kernel

theorem directions_ok {c d : UInt8} (hc : c.toNat<16) (hd : d.toNat<4) :
    (turn c d).toNat<4 ∧
    ((c+1)%16).toNat = (move c.toNat (aim d)).1 ∧
    aim (turn c d) = (move c.toNat (aim d)).2 := by
  simpa only [Nat.toUInt8_eq,UInt8.ofNat_toNat] using directions ⟨c.toNat,hc⟩ ⟨d.toNat,hd⟩

theorem index_eq {x y : UInt64} (hx : x.toNat<98876) (hy : y.toNat<98839) :
    index x y=49438*y.toNat+x.toNat/2 := by
  simp [index,UInt64.toNat_div]
  omega

theorem index_lt {x y : UInt64} (hx : x.toNat<98876) (hy : y.toNat<98839) :
    index x y < bytes := by
  rw [index_eq hx hy]
  unfold bytes
  omega

theorem shifts {x y : UInt64} {d : UInt8} (h : allowed x y=true) (hd : d.toNat<4) :
    ((↑(nextX x d).toNat:Int)-49444,(↑(nextY y d).toNat:Int)-49418) =
      StripMotion.add ((x.toNat:Int)-49444,(y.toNat:Int)-49418) (aim d) := by
  simp [allowed,UInt64.lt_iff_toNat_lt] at h
  have dx : (x-1).toNat=x.toNat-1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le];simp;omega)
  have dy : (y-1).toNat=y.toNat-1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le];simp;omega)
  have four : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by
    simp only [←UInt8.toNat_inj];simp;omega
  rcases four with rfl|rfl|rfl|rfl <;>
    simp [nextX,nextY,aim,StripMotion.add,dx,dy] <;> omega

end TurmiteLean.Highways.Islands.Edge.Direct
