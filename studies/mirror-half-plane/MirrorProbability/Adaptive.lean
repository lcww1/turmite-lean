import MirrorProbability.PathLaw
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways
noncomputable section

abbrev Addr := ℕ × Cell
abbrev Tape := ℕ → Rotor
abbrev Fields := Addr → Rotor

structure Policy where
  q : Tape → ℕ → Addr
  past : ∀ x y k, (∀ j, j < k → x j = y j) → q x k = q y k
  distinct : ∀ x, Function.Injective (q x)

namespace Policy
variable (A : Policy)

/-- The completion beyond the known truncation is never inspected. -/
def read (y : Fields) (k : ℕ) : Rotor :=
  y (A.q (fun j => if _h : j < k then read y j else .left) k)
termination_by k

theorem read_at (y : Fields) (k : ℕ) : A.read y k = y (A.q (A.read y) k) := by
  rw [read]
  apply congrArg y
  apply A.past
  intro j hj
  simp only [dite_eq_left hj]

def truncation (n : ℕ) (x : Tape) (k : Fin n) := x k
def extend (n : ℕ) (z : Fin n → Rotor) (k : ℕ) :=
  if h : k < n then z ⟨k,h⟩ else Rotor.left

theorem prefix_meas (n : ℕ) : Measurable (truncation n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

def fixed (x : Tape) (y : Fields) (k : ℕ) := y (A.q x k)

theorem fixed_meas (x : Tape) : Measurable (A.fixed x) :=
  Measurable.of_eval fun k => measurable_pi_apply (A.q x k)

theorem match_prefix (x : Tape) (n : ℕ) (y : Fields) :
    truncation n (A.read y) = truncation n x ↔ truncation n (A.fixed x y) = truncation n x := by
  have get (u : Tape) : truncation n u = truncation n x ↔ ∀ k, k < n → u k = x k :=
    ⟨fun h k hk => congrFun h ⟨k,hk⟩, fun h => funext fun k => h k k.isLt⟩
  rw [get,get]
  constructor
  · intro h k hk
    have e := A.past (A.read y) x k (fun j hj => h j (by omega))
    rw [← h k hk, A.read_at y k, e]
    rfl
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have e := A.past (A.read y) x k (fun j hj => ih j hj (by omega))
      rw [A.read_at, e]
      exact h k hk

theorem fiber (n : ℕ) (z : Fin n → Rotor) :
    (truncation n ∘ A.read) ⁻¹' {z} = (truncation n ∘ A.fixed (extend n z)) ⁻¹' {z} := by
  ext y
  have back : truncation n (extend n z) = z := by funext k; simp [truncation,extend,k.isLt]
  simpa only [mem_preimage,mem_singleton_iff,Function.comp_apply,back] using
    A.match_prefix (extend n z) n y

theorem block_meas (n : ℕ) : Measurable (truncation n ∘ A.read) := by
  intro t _
  have e : (truncation n ∘ A.read) ⁻¹' t = ⋃ z : t, (truncation n ∘ A.read) ⁻¹' {z.val} := by
    ext y
    simp
  rw [e]
  apply MeasurableSet.iUnion
  intro z
  rw [A.fiber]
  exact ((prefix_meas n).comp (A.fixed_meas _)) (measurableSet_singleton _)

theorem read_meas : Measurable A.read := by
  apply Measurable.of_eval
  intro k
  exact (measurable_pi_apply (X := fun _ => Rotor) (⟨k,by omega⟩ : Fin (k+1))).comp
    (A.block_meas (k+1))

def planes (v : Word) : Measure Fields := Measure.infinitePi (fun _ : Addr => mass v)
instance (v : Word) : IsProbabilityMeasure (planes v) := by unfold planes; infer_instance

theorem block_law (v : Word) (n : ℕ) :
    ((planes v).map A.read).map (truncation n) = (iid v).map (truncation n) := by
  apply Measure.ext_of_singleton
  intro z
  have hx : (planes v).map (A.fixed (extend n z)) = iid v :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Addr => mass v) (A.distinct _)
  rw [← hx, Measure.map_map (prefix_meas _) A.read_meas,
    Measure.map_map (prefix_meas _) (A.fixed_meas _),
    Measure.map_apply (A.block_meas _) (measurableSet_singleton _),
    Measure.map_apply ((prefix_meas _).comp (A.fixed_meas _)) (measurableSet_singleton _),
    A.fiber]

/-- Adaptive sampling without address reuse preserves the infinite product law. -/
theorem deferred (v : Word) : (planes v).map A.read = iid v := by
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range s
  let B := (extend n) ⁻¹' (Set.pi (↑s) t)
  have e : (truncation n) ⁻¹' B = Set.pi (↑s) t := by
    ext x
    simp only [mem_preimage, B, Set.mem_pi]
    have eq (k : ℕ) (h : k ∈ (s : Set ℕ)) : extend n (truncation n x) k = x k := by
      simp [extend,truncation, Finset.mem_range.mp (hn h)]
    exact ⟨fun h k hk => (eq k hk) ▸ h k hk,fun h k hk => (eq k hk).symm ▸ h k hk⟩
  have mb : MeasurableSet B := (Set.to_countable B).measurableSet
  have H := congrArg (fun μ : Measure (Fin n → Rotor) => μ B) (A.block_law v n)
  simp only [Measure.map_apply (prefix_meas n) mb, e] at H
  exact H.trans (Measure.infinitePi_pi (fun _ : ℕ => mass v) (fun i _ => ht i))
end Policy
end
end TurmiteLean.Redraw.Probability
