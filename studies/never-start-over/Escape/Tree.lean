import Escape.Road
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Code (B n : ℕ) := Fin n → Fin B
variable {B n : ℕ}

def node (w : Code B n) : Mask :=
  Finset.univ.biUnion fun (i : Fin n) => digit i (w i)

def extend (w : Code B n) (t : Fin B) : Code B (n+1) :=
  Fin.snoc (α := fun _ => Fin B) w t

theorem digit_range {i t : ℕ} {d : Cell × Rotor} (m : d ∈ digit i t) :
    4*(i:ℤ) ≤ d.1.1-d.1.2 ∧ d.1.1-d.1.2 ≤ 4*i+2 ∧
    2*(t:ℤ)+2 ≤ d.1.2 ∧ d.1.2 ≤ 2*t+3 ∧ d.2=.right := by
  unfold digit at m
  rcases (mem_block _ _ _).mp m with rfl|rfl|rfl|rfl <;> simp only [and_true] <;> omega

theorem in_node {w : Code B n} {d : Cell × Rotor} :
    d ∈ node w ↔ ∃ i : Fin n, d ∈ digit i (w i) := by simp [node]

theorem code_inj : Function.Injective (node (B := B) (n := n)) := by
  intro w z eq
  funext i
  let d : Cell × Rotor := ((4*(i:ℤ)+(2*((w i).val:ℤ)+2)+1,2*((w i).val:ℤ)+2),.right)
  have m : d ∈ digit i (w i) := (mem_block _ _ _).mpr (.inl rfl)
  have h : d ∈ node z := eq ▸ (in_node.mpr ⟨i,m⟩ : d ∈ node w)
  obtain ⟨j,k⟩ := in_node.mp h
  have a := digit_range m
  have b := digit_range k
  have ij : i=j := by omega
  subst j
  omega

theorem lower_node {w : Code B n} {d : Cell × Rotor} (h : d ∈ node w) :
    d.1.1-d.1.2 ≤ 4*(n:ℤ)-2 ∧ 2 ≤ d.1.2 ∧ d.2=.right := by
  obtain ⟨i,u⟩ := in_node.mp h
  have := digit_range u
  exact ⟨by omega,by omega,this.2.2.2.2⟩

theorem small (w : Code B n) : (node w).card ≤ 4*n := by
  unfold node
  refine Finset.card_biUnion_le.trans ?_
  simp [digit,block_four,mul_comm]

theorem old (w : Code B n) (t : Fin B) (s : Rotor) :
    paintAt (4*n) (2*(t:ℤ)+2) s ∈ fits (node w) := by
  intro d h
  obtain ⟨⟨x,y⟩,r⟩ := d
  obtain ⟨u,b,rfl⟩ := lower_node h
  dsimp at u b
  simp only [paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega

theorem attach_digit (w : Code B n) (t : Fin B) :
    node (extend w t) = node w ∪ digit n t := by
  ext d
  rw [in_node, Finset.mem_union,in_node]
  constructor
  · rintro ⟨i,m⟩
    cases i using Fin.lastCases with
    | last => exact .inr (by simpa [extend] using m)
    | cast j => exact .inl ⟨j,by simpa [extend] using m⟩
  · rintro (⟨j,m⟩|m)
    · exact ⟨j.castSucc,by simpa [extend] using m⟩
    · exact ⟨Fin.last n,by simpa [extend] using m⟩

theorem short_ok (w : Code B n) (t : Fin B) :
    paintAt (4*n) (2*(t:ℤ)+2) .right ∈ fits (node (extend w t)) := by
  intro d h
  rw [attach_digit,Finset.mem_union] at h
  rcases h with m|m
  · exact old w t .right d m
  unfold digit at m
  rcases (mem_block _ _ _).mp m with rfl|rfl|rfl|rfl <;>
    simp only [paintAt,Prod.mk.injEq] <;> split_ifs <;> first | rfl | omega

theorem node_weight (v : Word) (w : Code B n) :
    low v ^ (4*n) ≤ weight v (node w) := by
  apply weigh (f := fun _ => .right) _ (small w)
  intro d h
  exact (lower_node h).2.2.symm

/-- Read both one-lap conductances from the even endpoints, towards the
same intermediate mask. The old locks and a whole route fit a finite budget. -/
theorem bridge (v : Word) (w : Code B n) (t : Fin B) :
    ∃ y, low v ^ (12*n+8*B+6) ≤ weight v (node w)*kernel v (node w) y ∧
      low v ^ (12*n+8*B+6) ≤ weight v (node (extend w t))*kernel v (node (extend w t)) y := by
  obtain ⟨z,u,k⟩ := from_start n t
  refine ⟨node w ∆ z,?_,?_⟩
  · apply edge (old w t .left) _ (show (node w).card + (4+(8*n+8*t.val+10)) ≤ _ by
      have := small w; omega)
    rw [change];exact u
  · have e : node (extend w t) ∆ (node w ∆ z) = z ∆ digit n t := by
      rw [attach_digit]
      ext d
      have sep (h : d ∈ node w) (m : d ∈ digit n t) : False := by
        have := lower_node h
        have := digit_range m
        omega
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      grind
    apply edge (short_ok w t) _ (show (node (extend w t)).card + (8*n+8*t.val+10) ≤ _ by
      have := small (extend w t);omega)
    rw [e];exact k

end
end TurmiteLean.Redraw.Probability.Escape
