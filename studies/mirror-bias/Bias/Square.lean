import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open TurmiteLean.EvenDilation

/-- Two distinct charged endpoints on each occupied line. -/
def ends (A L : Finset Cell) (f : Cell → ℤ) := ∀ p ∈ A,
  ∃ i ∈ L, ∃ j ∈ L, f i = f p ∧ f j = f p ∧ i ≠ j

theorem twoLines {A L : Finset Cell} {f : Cell → ℤ}
    (h : ends A L f) (small : L.card ≤ 4) {u v : Cell}
    (a : u ∈ A) (b : v ∈ A) (d : f u ≠ f v) :
    L.card = 4 ∧ ∀ x ∈ A, f x = f u ∨ f x = f v := by
  obtain ⟨i,hi,j,hj,ei,ej,ij⟩ := h u a
  obtain ⟨k,hk,l,hl,ek,el,kl⟩ := h v b
  let T : Finset Cell := {i,j,k,l}
  have w : T.card = 4 := by
    have ik : i ≠ k := by grind
    have il : i ≠ l := by grind
    have jk : j ≠ k := by grind
    have jl : j ≠ l := by grind
    simp [T,ij,ik,il,jk,jl,kl]
  have e : T = L := Finset.eq_of_subset_of_card_le
    (by intro x hx;simp [T] at hx;rcases hx with rfl|rfl|rfl|rfl <;>assumption) (by omega)
  refine ⟨e ▸ w,?_⟩
  intro x hx
  obtain ⟨y,hy,z,_,ey,_⟩ := h x hx
  rw [← e] at hy
  simp only [T,Finset.mem_insert,Finset.mem_singleton] at hy
  grind

/-- Closed nonempty marked-side support under a four-lock budget.
Horizontal and vertical neighbours arise from the tile certificate. -/
theorem square {A L : Finset Cell} (ne : A.Nonempty) (sub : L ⊆ A)
    (row : ends A L Prod.snd) (col : ends A L Prod.fst)
    (hor : ∀ p ∈ A, ∃ u ∈ A, u.2=p.2 ∧ |u.1-p.1|=1)
    (vert : ∀ p ∈ A, ∃ u ∈ A, u.1=p.1 ∧ |u.2-p.2|=1)
    (small : L.card ≤ 4) :
    L.card = 4 ∧ L = A ∧ ∃ x y : ℤ, A = ({x,x+1} : Finset ℤ) ×ˢ ({y,y+1} : Finset ℤ) := by
  obtain ⟨⟨a,b⟩,h⟩ := ne
  obtain ⟨⟨c,d⟩,u,_,s⟩ := hor _ h
  obtain ⟨⟨e,g⟩,v,_,t⟩ := vert _ h
  change |c-a| = 1 at s
  change |g-b| = 1 at t
  have ss : c-a=1 ∨ c-a= -1 := by rw [abs_eq (by norm_num)] at s;exact s
  have tt : g-b=1 ∨ g-b= -1 := by rw [abs_eq (by norm_num)] at t;exact t
  have mm : min a c = a ∨ min a c = c := min_choice _ _
  have nn : min b g = b ∨ min b g = g := min_choice _ _
  have u1 := min_le_left a c
  have u2 := min_le_right a c
  have u3 := min_le_left b g
  have u4 := min_le_right b g
  obtain ⟨l,r⟩ := twoLines row small h v (by simp;omega)
  obtain ⟨_,k⟩ := twoLines col small h u (by simp;omega)
  let B := ({min a c,min a c + 1} : Finset ℤ) ×ˢ ({min b g,min b g + 1} : Finset ℤ)
  have o : A ⊆ B := by
    intro p hp
    have i := r p hp
    have j := k p hp
    simp only [B,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
    simp only at i j
    omega
  have card : B.card = 4 := by simp [B,Finset.card_product]
  have eq : L = B := Finset.eq_of_subset_of_card_le (sub.trans o) (by omega)
  have same := Finset.Subset.antisymm sub (show A ⊆ L by rw [eq];exact o)
  exact ⟨l,same,min a c,min b g,same.symm.trans eq⟩

end
end TurmiteLean.Redraw.Probability.Bias
