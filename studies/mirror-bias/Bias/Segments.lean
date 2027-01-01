import Bias.Four
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}


def externalTurn (r : Rotor) (i : ℕ) (f : Tiles) (j : ℕ) : ℝ :=
  if (path f j).1 ∈ rect i then 0 else signed r (f (path f j).1)

def spent (i : ℕ) (f : Tiles) (j : ℕ) : ℝ := ind ((path f j).1 ∈ rim i)

def extraRead (i n : ℕ) (f : Tiles) (k : ℕ) : ℝ :=
  ind (k < n ∧ (path f k).1 ∉ rect i)

theorem borderCell {i : ℕ} {p : Position}
    (f : Tiles) (m : p.1 ∈ rect i) (t : 0 ≤ (next f p).1.2)
    (k : (next f p).1 ∉ rect i) : p.1 ∈ rim i := by
  cases i with
  | zero => exact m
  | succ n =>
    refine Finset.mem_sdiff.mpr ⟨m,?_⟩
    intro l
    apply k
    unfold next at t ⊢
    generalize Parity.turn (f p.1) p.2 = z at t ⊢
    cases z <;> simp [neighbour,rect] at * <;> omega

theorem nextBox {i n k : ℕ} {f : Tiles} (l : k < n) (e : (path f k).1 ∉ rect i) :
    ∃ j, k < j ∧ j ≤ n ∧ (j = n ∨ (path f j).1 ∈ rect i) ∧
      ∀ t, k ≤ t → t < j → (path f t).1 ∉ rect i := by
  have ex : ∃ j, k ≤ j ∧ (j = n ∨ (path f j).1 ∈ rect i) := ⟨n,l.le,.inl rfl⟩
  obtain ⟨a,b⟩ := Nat.find_spec ex
  have u := Nat.find_min' ex (show k ≤ n ∧ (n = n ∨ (path f n).1 ∈ rect i) from ⟨l.le,.inl rfl⟩)
  refine ⟨_,lt_of_le_of_ne a ?_,u,b,fun t p q w => Nat.find_min ex q ⟨p,.inr w⟩⟩
  intro eq
  rw [← eq] at b
  exact b.elim (ne_of_lt l) e

/-- A suffix starting outside the box needs at most one extra credit.
Every subsequent departure is paid by its preceding ring read. -/
theorem suffixBound {n : ℕ} (h : Ended f n) (i : ℕ) (r : Rotor) (k : ℕ) (l : k ≤ n)
    (g : lowGate i (points f k)) :
    |∑ j ∈ Finset.Ico k n, externalTurn r i f j| ≤
      4 * ((∑ j ∈ Finset.Ico k n, spent i f j) + extraRead i n f k) := by
  generalize hm : n-k = m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases eq_or_lt_of_le l with eq|u
    · rw [eq];simp [extraRead,ind]
    by_cases a : (path f k).1 ∈ rect i
    · have q := ih (n-(k+1)) (by omega) (k+1) u (outGate (p:=path f k) f a) rfl
      have d : extraRead i n f (k+1) ≤ spent i f k := by
        unfold extraRead spent
        exact_mod_cast ind_mono (fun z : k+1 < n ∧ (path f (k+1)).1 ∉ rect i => borderCell (p:=path f k) f a (h.top _ z.1) z.2)
      rw [Finset.sum_eq_sum_Ico_succ_bot u, Finset.sum_eq_sum_Ico_succ_bot u (spent i f)]
      have z : extraRead i n f k = 0 := by simp [extraRead,ind,a]
      rw [z,add_zero,show externalTurn r i f k = 0 from ite_eq_left a,zero_add]
      linarith only [q,d]
    obtain ⟨b,v,t,w,c⟩ := nextBox u a
    have y : lowGate i (points f b) := lastGate (p:=path f b)
      (w.elim (fun q => .inr (q.symm ▸ h.stop)) Or.inl)
    have q := ih (n-b) (by omega) b t y rfl
    have z : extraRead i n f b = 0 := by
      rcases w with rfl|d
      · simp [extraRead,ind]
      · simp [extraRead,ind,d]
    rw [z,add_zero] at q
    have x : |∑ j ∈ Finset.Ico k b, externalTurn r i f j| ≤ 4 := by
      have o (j) (p : j ∈ Finset.Ico k b) :
          externalTurn r i f j = signed r (f (path f j).1) :=
        ite_eq_right (c j (Finset.mem_Ico.mp p).1 (Finset.mem_Ico.mp p).2)
      rw [Finset.sum_congr rfl o]
      exact excursionReal h i r v t g y c
    have d : 0 ≤ ∑ j ∈ Finset.Ico k b, spent i f j :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have e : extraRead i n f k = 1 := by simp [extraRead,ind,u,a]
    rw [← Finset.sum_Ico_consecutive (externalTurn r i f) v.le t,
        ← Finset.sum_Ico_consecutive (spent i f) v.le t,e]
    refine (abs_add_le _ _).trans ?_
    linarith only [x,q,d]

end
end TurmiteLean.Redraw.Probability.Bias
