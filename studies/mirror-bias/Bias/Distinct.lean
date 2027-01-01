import Bias.Geodesic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {x y a b c d : Cell} {ds : List Cell}

def pathTiles (x : Cell) : List Cell → Finset Cell
  | [] => ∅
  | d::l => insert (tileBetween (tip x l) (tip x (d::l))) (pathTiles x l)

theorem usedBefore (h : Short s f x ds) (hc : c ∈ pathTiles x ds)
    (b : link s c a y) : ∃ j ≤ ds.length, Via s f x y j := by
  induction h with
  | nil => simp [pathTiles] at hc
  | @cons l d e t z p m ih =>
    rw [pathTiles,(bondData p).2,Finset.mem_insert] at hc
    rcases hc with rfl | u
    · have alt : y = tip x l ∨ y = tip x (d::l) := by
        unfold link at p b;grind
      rcases alt with rfl | rfl
      · exact ⟨_,Nat.le_succ _,shortVia t⟩
      · exact ⟨_,le_rfl,.step (shortVia t) z p⟩
    · obtain ⟨j,q,w⟩ := ih u
      exact ⟨j,q.trans (Nat.le_succ _),w⟩

theorem separateBonds (h : Short s f x ds) :
    (pathTiles x ds).card = ds.length ∧ ∀ c ∈ pathTiles x ds, f c = s := by
  induction h with
  | nil => simp [pathTiles]
  | @cons l d e t z p m ih =>
    rw [pathTiles,(bondData p).2]
    have fresh : e ∉ pathTiles x l := by
      intro b
      obtain ⟨j,q,w⟩ := usedBefore t b p
      have := m j w
      omega
    rw [Finset.card_insert_of_notMem fresh,ih.1]
    refine ⟨rfl,?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl|q
    · exact z
    · exact ih.2 c q

theorem pathChance (v : Word) (s : Rotor) (x : Cell) (ds : List Cell) (n : ℕ) :
    (plane v).real {g | Short s g x ds ∧ ds.length = n} ≤ chance v s ^ n := by
  let A := {g | Short s g x ds ∧ ds.length = n}
  by_cases h : A.Nonempty
  · obtain ⟨g,t,rfl⟩ := h
    have u : A ⊆ (↑(pathTiles x ds) : Set Cell).pi (fun _ => {s}) :=
      fun _ hg c hc => (separateBonds hg.1).2 c hc
    refine (measureReal_mono (μ:=plane v) u).trans ?_
    rw [measureReal_def,plane,Measure.infinitePi_pi (fun _ : Cell => mass v) (fun _ _ => measurableSet_singleton _)]
    simp [Finset.prod_const,(separateBonds t).1,chance]
  · rw [show {g | Short s g x ds ∧ ds.length = n} = ∅ from not_nonempty_iff_eq_empty.mp h,
      measureReal_empty]
    exact pow_nonneg (ch01 v s).1 _

end
end TurmiteLean.Redraw.Probability.Bias
