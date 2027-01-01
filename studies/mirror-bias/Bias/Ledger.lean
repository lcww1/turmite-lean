import Bias.Ordered
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

def spanOf (f : Tiles) := if h : ∃ n, Ended f n then h.choose else 0

theorem validArc {z} (h : Walk f home z) :
    Ended f (spanOf f) ∧ ∀ c, (c,f c) ∈ z ↔ reads f (spanOf f) c % 2 = 1 := by
  obtain ⟨n,a,b⟩ := finish h
  have m : ∃ n, Ended f n := ⟨n,a⟩
  have g := m.choose_spec
  have eq : m.choose = n := by
    rcases lt_trichotomy m.choose n with t|t|t
    · exact (not_lt_of_ge (a.top _ t) g.stop).elim
    · exact t
    · exact (not_lt_of_ge (g.top _ t) a.stop).elim
  rw [spanOf,dite_eq_left m,eq]
  exact ⟨a,b⟩

theorem pinIff {x} (h : f ∈ fits x) (c : Cell) : (c,f c) ∈ x ↔ pinned c x :=
  ⟨fun a => Finset.mem_image_of_mem _ a,pinFits h⟩

theorem readIdentity {x y} (k : AnyKey v x) (e : f ∈ event x y) (c : Cell) :
    reads f (spanOf f) c + ind (pinned c y) =
      2 * ind (Hit f c ∧ ¬pinned c x) + ind (pinned c x) := by
  obtain ⟨a,b⟩ := validArc e.2
  have p := b c
  rw [Finset.mem_symmDiff,pinIff e.1,pinIff (matching e)] at p
  have l := atMostTwo a c
  have t := hitReads a c
  have m : Hit f c → pinned c x → ¬pinned c y := fun h => unlock k e h
  by_cases u : pinned c x <;> by_cases w : pinned c y <;> by_cases d : Hit f c <;>
    simp [u,w,d,ind] at p t m ⊢ <;> omega

theorem stored {x} (h : f ∈ fits x) {c} (p : pinned c x) : fixedLocks x c = f c := by
  have t : fixedLocks x ∈ fits x := by
    rw [fixedLocks,dite_eq_left (show ∃ f, f ∈ fits x from ⟨f,h⟩)]
    exact Exists.choose_spec _
  exact t _ (pinFits h p)

def rotation (r : Rotor) (S : Finset Cell) (f : Tiles) :=
  ∑ j ∈ Finset.range (spanOf f), if (path f j).1 ∈ S then signed r (f (path f j).1) else 0

def loadAt (S : Finset Cell) (f : Tiles) :=
  ∑ j ∈ Finset.range (spanOf f), (ind ((path f j).1 ∈ S) : ℝ)

theorem byCell (S : Finset Cell) (f : Tiles) (a : Cell → ℝ) :
    (∑ j ∈ Finset.range (spanOf f), if (path f j).1 ∈ S then a (path f j).1 else 0) =
      ∑ c ∈ S, (reads f (spanOf f) c : ℝ) * a c := by
  simp only [reads,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ind,ite_mul,Finset.sum_ite_eq]

theorem arcLedger {x y} {g : Tiles} (k : AnyKey v x) (e : board x g ∈ event x y)
    (r : Rotor) (S : Finset Cell) :
    rotation r S (board x g) + leftOver r S y =
       (∑ c ∈ S, if freshHit x c g then 2*signed r (g c) else 0) + leftOver r S x ∧
    loadAt S (board x g) + (∑ c ∈ S, (ind (pinned c y) : ℝ)) =
       (∑ c ∈ S, if freshHit x c g then (2:ℝ) else 0) + ∑ c ∈ S, (ind (pinned c x) : ℝ) := by
  have u (c) : (reads (board x g) (spanOf (board x g)) c : ℝ) + ind (pinned c y) =
      2 * ind (freshHit x c g) + ind (pinned c x) := by
    unfold freshHit
    exact_mod_cast readIdentity k e c
  constructor
  · unfold rotation leftOver
    rw [byCell S _ (fun c => signed r (board x g c)),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have t := congrArg (fun m : ℝ => m * signed r (board x g c)) (u c)
    simp only [add_mul] at t
    have z : freshHit x c g → board x g c = g c := by
      rintro ⟨_,m⟩
      unfold pinned at m
      simp [board,force,weave,m]
    by_cases a : pinned c x <;> by_cases b : pinned c y <;> by_cases d : freshHit x c g <;>
      simp [a,b,d,ind,stored e.1,stored (matching e),z] at t ⊢ <;> exact t
  · have w : loadAt S (board x g) = ∑ c ∈ S, (reads (board x g) (spanOf (board x g)) c : ℝ) := by
      simpa [loadAt,ind] using byCell S (board x g) (fun _ => 1)
    rw [w,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases d : freshHit x c g <;> simpa [d,ind] using u c

end
end TurmiteLean.Redraw.Probability.Bias
