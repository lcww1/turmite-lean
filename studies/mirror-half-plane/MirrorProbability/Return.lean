import MirrorProbability.Fields
import MirrorProbability.Uniform

/-! Recurrence as a measurable path property and the law of an independent plane. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section

def Recurrent (p : ℕ → Position) : Prop :=
  ∀ t, p t = home → ∃ n, 0 < n ∧ p (t+n) = home

theorem rec_meas : MeasurableSet {p | Recurrent p} := by
  let A := fun t : ℕ => {p : ℕ → Position | p t = home}
  have ma (t : ℕ) : MeasurableSet (A t) :=
    (measurable_pi_apply (X := fun _ : ℕ => Position) t) (measurableSet_singleton home)
  have e : {p | Recurrent p} =
      ⋂ t : ℕ, ((A t)ᶜ ∪ ⋃ n : ℕ, A (t+(n+1))) := by
    ext p
    simp only [A,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_union,Set.mem_compl_iff,
      Set.mem_iUnion,Recurrent]
    constructor
    · intro h t
      by_cases ht : p t = home
      · obtain ⟨_ | n,hn,e⟩ := h t ht
        · omega
        · exact .inr ⟨n,e⟩
      · exact .inl ht
    · intro h t ht
      obtain ⟨n,e⟩ := (h t).resolve_left (not_not.mpr ht)
      exact ⟨n+1,by omega,e⟩
  rw [e]
  exact MeasurableSet.iInter fun t => (ma t).compl.union (MeasurableSet.iUnion fun n => ma _)

theorem unbounded {p : ℕ → Position} (zero : p 0 = home) (h : Recurrent p) (m : ℕ) :
    ∃ t, m ≤ t ∧ p t = home := by
  induction m with
  | zero => exact ⟨0,le_rfl,zero⟩
  | succ m ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨n,hn,g⟩ := h t e
    exact ⟨t+n,by omega,g⟩

def plane (v : Word) : Measure (Cell → Rotor) := Measure.infinitePi (fun _ : Cell => mass v)
end
end TurmiteLean.Redraw.Probability
