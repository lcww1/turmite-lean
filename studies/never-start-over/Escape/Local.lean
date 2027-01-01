import Home
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Entries in the field which suffice to determine an arc. -/
def Budget (f : Tiles) (p : Position) (z : Mask) (k : ℕ) : Prop :=
  ∃ d : Mask, f ∈ fits d ∧ d.card ≤ k ∧ ∀ g ∈ fits d, Walk g p z

theorem stopB (f : Tiles) {p : Position} (h : p.1.2 < 0) : Budget f p ∅ 0 :=
  ⟨∅,by simp [fits],by simp,fun _ _ => .stop h⟩

theorem pushB {f : Tiles} {p q : Position} {z : Mask} {k : ℕ}
    (e : next f p = q) (h : 0 ≤ p.1.2) (b : Budget f q z k) :
    Budget f p (z ∆ {(p.1,f p.1)}) (k+1) := by
  obtain ⟨d,u,s,a⟩ := b
  refine ⟨insert (p.1,f p.1) d,?_,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ s),?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl|m
    · rfl
    · exact u _ m
  · intro g hg
    have m : g p.1 = f p.1 := hg _ (Finset.mem_insert_self _ _)
    rw [← m]
    apply prepend (q := q) _ h (a g fun c hc => hg c (Finset.mem_insert_of_mem hc))
    simpa only [next,m] using e

/-- The long arc can use four extra entries. -/
def Duo (f g : Tiles) (p : Position) (d : Mask) (k : ℕ) (extra : ℕ := 4) : Prop :=
  ∃ z, Budget f p z (extra+k) ∧ Budget g p (z ∆ d) k

theorem bothB {f g : Tiles} {p q : Position} {d : Mask} {k extra : ℕ}
    (e : next f p = q) (h : 0 ≤ p.1.2) (same : f p.1 = g p.1)
    (b : Duo f g q d k extra) : Duo f g p d (k+1) extra := by
  obtain ⟨z,u,w⟩ := b
  refine ⟨_,pushB e h u,?_⟩
  have eg : next g p = q := by simpa only [next,same] using e
  rw [symmDiff_right_comm,same]
  exact pushB eg h w

def low (v : Word) : ℝ≥0∞ := min (mass v {Rotor.right}) (mass v {Rotor.left})

theorem low_pos {v : Word} (V : Both v) : 0 < low v :=
  lt_min (mass_pos V _) (mass_pos V _)

theorem low_le (v : Word) : low v ≤ 1 :=
  (min_le_left _ _).trans (prob_le_one)

theorem weigh {v : Word} {f : Tiles} {x : Mask} {k : ℕ} (a : f ∈ fits x)
    (s : x.card ≤ k) : low v ^ k ≤ weight v x := by
  rw [product_weight v a]
  calc
    _ ≤ low v ^ (x.image Prod.fst).card :=
      pow_le_pow_of_le_one (by simp) (low_le _) (Finset.card_image_le.trans s)
    _ = ∏ _c ∈ x.image Prod.fst, low v := by rw [Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro c _
      cases f c <;> simp [low]

theorem edge {v : Word} {f : Tiles} {x y : Mask} {k m : ℕ}
    (a : f ∈ fits x) (b : Budget f home (x ∆ y) k) (s : x.card + k ≤ m) :
    low v ^ m ≤ weight v x * kernel v x y := by
  obtain ⟨d,u,r,j⟩ := b
  have e : f ∈ fits (x ∪ d) := by
    intro c h
    rcases Finset.mem_union.mp h with i|i
    · exact a _ i
    · exact u _ i
  have z : (x ∪ d).card ≤ m :=
    (Finset.card_union_le x d).trans (by omega)
  rw [flux]
  apply (weigh e z).trans
  exact measure_mono fun g hg => ⟨fun c h => hg c (Finset.mem_union_left _ h),
    j g fun c h => hg c (Finset.mem_union_right _ h)⟩

end
end TurmiteLean.Redraw.Probability.Escape
