import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Common samples at a nonparallel intersection. The proof uses the five
allowed directions and integer starts. It does not assume that the sample
sets have been attained by any walk. -/
namespace TurmiteLean.CornerCounts

inductive Dir where | flat | unitDiag | steep | shallow | doubleDiag

def dx : Dir → ℤ | .flat | .unitDiag | .steep => 1 | .shallow | .doubleDiag => 2
def dy : Dir → ℤ | .flat => 0 | .unitDiag | .shallow => 1 | .steep | .doubleDiag => 2
def det (u v : Dir) := dx u * dy v - dy u * dx v

theorem small (a b : Dir) : (det a b).natAbs ≤ 3 := by cases a <;> cases b <;> decide

theorem fork (a b c : Dir) (h : (det a b).natAbs = 3) :
    (det c a).natAbs = 3 ∨ (det c b).natAbs = 3 ∨ (det a c).natAbs ≠ 0 ∧ (det a c).natAbs ≠ 3 := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem den_dvd (q : ℚ) (d z : ℤ) (h : q * d = z) : q.den ∣ d.natAbs := by
  by_cases zero : d = 0
  · simp [zero]
  have e : q = Rat.divInt z d := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff (by exact_mod_cast zero : (d:ℚ) ≠ 0)).mpr h
  rw [e]
  simpa using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z d)

theorem sampled (q : ℚ) (k : ℕ) : (∃ m : ℤ, q * k = m) ↔ q.den ∣ k := by
  constructor
  · rintro ⟨m,e⟩
    simpa using den_dvd q k m (by simpa)
  · rintro ⟨t,rfl⟩
    refine ⟨q.num * (t:ℤ),?_⟩
    push_cast
    rw [← mul_assoc,Rat.mul_den_eq_num]

structure Family (ι : Type) where
  d : ι → Dir
  x : ι → ℤ
  y : ι → ℤ
  t : ι → ℚ
  sameX : ∀ a b, (x a:ℚ) + t a * dx (d a) = (x b:ℚ) + t b * dx (d b)
  sameY : ∀ a b, (y a:ℚ) + t a * dy (d a) = (y b:ℚ) + t b * dy (d b)
  partner : ∀ a, ∃ b, det (d a) (d b) ≠ 0

namespace Family
variable {ι : Type} (F : Family ι)

theorem eliminates (a b : ι) :
    (F.t a).den ∣ (det (F.d a) (F.d b)).natAbs := by
  refine den_dvd _ _ ((F.x b - F.x a)*dy (F.d b)-(F.y b - F.y a)*dx (F.d b)) ?_
  unfold det
  push_cast
  linear_combination (dy (F.d b):ℚ) * F.sameX a b - (dx (F.d b):ℚ) * F.sameY a b

theorem bound (a : ι) : (F.t a).den ≤ 3 := by
  obtain ⟨b,h⟩ := F.partner a
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (F.eliminates a b)).trans (small _ _)

theorem triple (a b : ι) (h : (F.t a).den = 3) (ne : det (F.d a) (F.d b) ≠ 0) :
    (det (F.d a) (F.d b)).natAbs = 3 := by
  have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (F.eliminates a b)
  have hi := small (F.d a) (F.d b)
  omega

theorem excludes_two (a : ι) (ha : (F.t a).den = 3) (c : ι) : (F.t c).den ∣ 3 := by
  obtain ⟨b,hb⟩ := F.partner a
  rcases fork _ _ (F.d c) (F.triple a b ha hb) with u|u|⟨h,k⟩
  · rw [← u];exact F.eliminates c a
  · rw [← u];exact F.eliminates c b
  · exact (k (F.triple a c ha (by intro z; simp [z] at h))).elim

/-- No intersection can require both a half and a third. A common
multiple of six never occurs as the least sampling period. -/
theorem sampling_period :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 ∧ ∀ k : ℕ, (∀ a, ∃ m : ℤ, F.t a * k = m) ↔ d ∣ k := by
  by_cases h : ∃ a, (F.t a).den = 3
  · obtain ⟨a,ha⟩ := h
    refine ⟨3,by decide,by decide,fun k => ⟨fun ok => ?_,fun u c => ?_⟩⟩
    · rw [← ha]; exact (sampled _ _).mp (ok a)
    · exact (sampled _ _).mpr ((F.excludes_two a ha c).trans u)
  · by_cases g : ∃ a, (F.t a).den = 2
    · obtain ⟨a,ha⟩ := g
      refine ⟨2,by decide,by decide,fun k => ⟨fun ok => ?_,fun u c => ?_⟩⟩
      · rw [← ha]; exact (sampled _ _).mp (ok a)
      · apply (sampled _ _).mpr
        have n : (F.t c).den ≠ 3 := fun p => h ⟨c,p⟩
        have := F.bound c
        have := (F.t c).den_pos
        rcases (show (F.t c).den = 1 ∨ (F.t c).den = 2 by omega) with e|e
        · rw [e];exact one_dvd _
        · rw [e];exact u
    · refine ⟨1,by decide,by decide,fun k => ⟨fun _ => one_dvd _,fun _ c => ?_⟩⟩
      have n : (F.t c).den ≠ 3 := fun p => h ⟨c,p⟩
      have m : (F.t c).den ≠ 2 := fun p => g ⟨c,p⟩
      have := F.bound c
      have := (F.t c).den_pos
      exact (sampled _ _).mpr (by rw [show (F.t c).den = 1 by omega]; exact one_dvd _)
end Family

def formula (a b c d : ℚ) (k : ℕ) : ℚ :=
  a*k+b+(if 2 ∣ k then c else 0)+(if 3 ∣ k then d else 0)

theorem four_counts (a b c d : ℚ) :
    let C := formula a b c d
    let A := (C 5 - C 1) / 4
    let B := C 1 - A
    formula A B (C 2 - 2*A - B) (C 3 - 3*A - B) = C := by
  dsimp only
  have f1 : formula a b c d 1 = a+b := by norm_num [formula]
  have f2 : formula a b c d 2 = 2*a+b+c := by norm_num [formula]; ring
  have f3 : formula a b c d 3 = 3*a+b+d := by norm_num [formula]; ring
  have f5 : formula a b c d 5 = 5*a+b := by norm_num [formula]; ring
  rw [f1,f2,f3,f5,show (5*a+b-(a+b))/4=a by ring,show a+b-a=b by ring,
      show 2*a+b+c-2*a-b=c by ring,show 3*a+b+d-3*a-b=d by ring]
end TurmiteLean.CornerCounts
