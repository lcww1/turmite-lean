import Bounds

namespace StripMotion
open StripGeometry
namespace Band
variable (b : Band) (s t : Packed)

/-- Each cell needs either an earlier departure or a checked final
departure count at a site covered by the transported reference tape. -/
def paidAt (z : Cell) : Bool :=
  decide (0 < b.frame.decode s.code z) ||
    (b.keep z && decide (0 < b.frame.decode t.code z))

def areaTest (z : Cell) : Bool :=
  !decide (b.plan.Exterior 0 z) ||
    ((decide (b.plan.Exterior b.plan.step z) || b.paidAt s t z) &&
     (!decide (0 < b.frame.decode s.code z) ||
       (b.destinations z).all (b.paidAt s t)))

def areaCheck (l r : Nat) : Bool :=
  (List.range (r-l)).all fun i =>
    (List.range b.frame.width).all fun j =>
      b.areaTest s t (b.frame.west+j,b.frame.south+(l+i:Nat))

def AreaRows (l r : Nat) : Prop :=
  ∀ i, l ≤ i → i < r → ∀ j, j < b.frame.width →
    b.areaTest s t (b.frame.west+j,b.frame.south+i) = true

theorem rowsChecked (l r : Nat) (h : b.areaCheck s t l r = true) : b.AreaRows s t l r := by
  intro i hl hr j hj
  have e := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hl] using List.all_eq_true.mp e j (List.mem_range.mpr hj)

theorem AreaRows.join {b : Band} {s t : Packed} {l m r : Nat}
    (h : b.AreaRows s t l m) (k : b.AreaRows s t m r) : b.AreaRows s t l r := by
  intro i hl hr
  by_cases e : i < m
  · exact h i hl e
  · exact k i (by omega) hr

theorem coverage {w : Word} (f : Certificate b.plan (raw w.cyclic))
    (mask : f.P = b.P)
    (initial : f.entrance = Packed.inflate b.frame s)
    (final : f.exit = Packed.inflate b.frame t)
    (size : ∀ z, ¬ b.plan.Exterior b.plan.step z → b.frame.Inside z)
    (checked : b.AreaRows s t 0 b.frame.height) : Cover f := by
  have test (z : Cell) (inside : b.frame.Inside z) (ext : b.plan.Exterior 0 z) :
      (b.plan.Exterior b.plan.step z ∨ b.paidAt s t z = true) ∧
      (¬ 0 < b.frame.decode s.code z ∨ (b.destinations z).all (b.paidAt s t) = true) := by
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp (b.frame.covers inside)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have a := checked i (Nat.zero_le _) (List.mem_range.mp hi) j (List.mem_range.mp hj)
    rw [eq] at a
    simpa only [areaTest,ext,decide_true,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not] using a
  have paid (z : Cell) (ok : b.paidAt s t z = true) : Paid f z := by
    unfold Paid
    rw [mask,initial,final]
    simpa only [paidAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Packed.inflate,P] using ok
  constructor
  · intro z ext near
    exact paid z ((test z (size z near) ext).1.resolve_left near)
  · intro z ext pos q e
    rw [initial] at pos
    change 0 < b.frame.decode s.code z at pos
    have inside : b.frame.Inside z := by
      by_cases h : b.frame.Inside z
      · exact h
      · simp [Panel.decode,h] at pos
    have ok := (test z inside ext).2.resolve_left (fun h => h pos)
    exact paid q (List.all_eq_true.mp ok q (b.covered e))

end Band
end StripMotion
