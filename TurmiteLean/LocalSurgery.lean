import TurmiteLean.TruchetOrientation
import TurmiteLean.Examples

namespace TurmiteLean.LocalSurgery
open SequentialRepairing TruchetOrientation SegmentExtraction ComponentCardinality

def tileGraph (s r : Tile) : AlternatingGraph Side := ⟨s.matching,r.matching⟩
def tileLabel (t : Tile) (s : Side) : Fin 2 := match t,s with
  | .neSw,.north | .neSw,.east | .nwSe,.north | .nwSe,.west => 0
  | _,_ => 1
def tileRepresentative (_t : Tile) (i : Fin 2) : Side := if i = 0 then .north else .south

theorem tile_connectivity (s r : Tile) (p q : Side) :
    (tileGraph s r).Connected p q ↔ s ≠ r ∨ tileLabel r p = tileLabel r q := by
  have period : ∀ s r : Tile, ∀ p : Side, (tileGraph s r).power 2 p = p := by
    intro s r p; cases s <;> cases r <;> cases p <;> decide
  have test : ∀ s r : Tile, ∀ p q : Side,
      ((∃ i : Fin 2, (tileGraph s r).power i.val p = q) ∨
       (∃ i : Fin 2, (tileGraph s r).power i.val ((tileGraph s r).segment.mate p) = q)) ↔
      s ≠ r ∨ tileLabel r p = tileLabel r q := by
    intro s r p q; cases s <;> cases r <;> cases p <;> cases q <;> decide
  rw [AlternatingGraph.connected_iff_two_orbits,
    AlternatingGraph.orbit_iff_period_representatives _ (by decide) (period s r p),
    AlternatingGraph.orbit_iff_period_representatives _ (by decide) (period s r _)]
  exact test s r p q

theorem tile_graph_same_count (t : Tile) : HasCardinality (tileGraph t t).Component 2 := by
  refine ⟨Examples.quotientClassification _ (tileLabel t) (tileRepresentative t) ?_ ?_⟩
  · intro p q; exact (tile_connectivity t t p q).trans (by simp)
  · cases t <;> decide
theorem tile_graph_different_count (s r : Tile) (h : s ≠ r) : HasCardinality (tileGraph s r).Component 1 := by
  refine ⟨Examples.quotientClassification _ (fun _ => 0) (fun _ => .north) ?_ ?_⟩
  · intro p q
    change (tileGraph s r).Connected p q ↔ (0 : Fin 1) = 0
    simp [tile_connectivity,h]
  · decide

noncomputable def singletonGraph (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) : AlternatingGraph Side :=
  ⟨sideMatching U x h,(U x).matching⟩

theorem singleton_graph_connectivity (U : Configuration) (x : Cell) (h : Terminates U (singleton x))
    (p q : (singleton x).Port) :
    (fixedSkeleton U (singleton x) h U).Connected p q ↔ (singletonGraph U x h).Connected p.side q.side := by
  constructor
  · intro conn
    induction conn with
    | refl => exact .refl _
    | @segment q _ ih =>
      have eq : ((matching U (singleton x) h).mate q).side = (sideMatching U x h).mate q.side := by
        simp only [sideMatching,singleton_side_spec]
      change (singletonGraph U x h).Connected p.side (((matching U (singleton x) h).mate q).side)
      rw [eq]; exact ih.segment
    | @repairing q _ ih =>
      change (singletonGraph U x h).Connected p.side ((U q.cell.val).mate q.side)
      rw [singleton_cell]; exact ih.repairing
  · intro conn
    have lift : ∀ a b, (singletonGraph U x h).Connected a b →
        (fixedSkeleton U (singleton x) h U).Connected (atSide x a) (atSide x b) := by
      intro a b conn
      induction conn with
      | refl => exact .refl _
      | @segment b _ ih =>
        change (fixedSkeleton U (singleton x) h U).Connected _
          (atSide x (((matching U (singleton x) h).mate (atSide x b)).side))
        rw [singleton_side_spec]; exact ih.segment
      | @repairing b _ ih => exact ih.repairing
    simpa only [singleton_side_spec] using lift _ _ conn

noncomputable def singletonComponentBijection (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) :
    Bijection (singletonGraph U x h).Component ((singleton x).AffectedComponents U) :=
  (quotientBijection (sideBijection x) _ _ (singleton_graph_connectivity U x h)).symm.trans
    (intermediateBijection U U (singleton x) h (fun _ _ => rfl))

theorem singleton_curve_connectivity (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) (p q : Side) :
    U.CurveConnected ⟨x,p⟩ ⟨x,q⟩ ↔ (singletonGraph U x h).Connected p q :=
  (intermediate_port_connectivity U U (singleton x) h (fun _ _ => rfl) (atSide x p) (atSide x q)).symm.trans
    (singleton_graph_connectivity U x h _ _)

def Split (U : Configuration) (x : Cell) : Prop := U.CurveConnected ⟨x,.north⟩ ⟨x,.south⟩
def Join (U : Configuration) (x : Cell) : Prop := ¬ Split U x

theorem singleton_graph_eq (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) (s : Tile)
    (hs : sideMatching U x h = s.matching) : singletonGraph U x h = tileGraph s (U x) := by
  unfold singletonGraph tileGraph; rw [hs]

/-- Opposite sides belong to the same curve precisely in the split case. -/
theorem split_iff_segments_different (U : Configuration) (x : Cell) (h : Terminates U (singleton x))
    (s : Tile) (hs : sideMatching U x h = s.matching) : Split U x ↔ s ≠ U x := by
  unfold Split; rw [singleton_curve_connectivity U x h,singleton_graph_eq U x h s hs,tile_connectivity]
  cases U x <;> simp [tileLabel]

theorem singleton_count (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) :
    (Split U x ∧ affectedCount U (singleton x) = 1) ∨ (Join U x ∧ affectedCount U (singleton x) = 2) := by
  obtain ⟨s,hs⟩ := singleton_segments_are_tile U x h
  have conn := split_iff_segments_different U x h s hs
  have transfer {n} (card : HasCardinality (tileGraph s (U x)).Component n) : affectedCount U (singleton x) = n := by
    rw [← singleton_graph_eq U x h s hs] at card
    obtain ⟨e⟩ := card
    exact affectedCount_eq _ _ ⟨(singletonComponentBijection U x h).symm.trans e⟩
  by_cases he : s = U x
  · subst s; exact Or.inr ⟨fun h => (conn.mp h) rfl,transfer (tile_graph_same_count _)⟩
  · exact Or.inl ⟨conn.mpr he,transfer (tile_graph_different_count _ _ he)⟩

theorem toggle_outside (U : Configuration) (x : Cell) : AgreeOutside U (toggle U x) (singleton x) := by
  intro c hc; exact (singleton x).unchanged_off_set U c hc

theorem toggle_at (U : Configuration) (x : Cell) : toggle U x x = (U x).switch :=
  (singleton x).switched_on_set U x (by simp [SequentialRepairing.singleton,ExchangedCells.Contains])

theorem toggle_side_matching (U : Configuration) (x : Cell) (h : Terminates U (singleton x))
    (h' : Terminates (toggle U x) (singleton x)) : sideMatching (toggle U x) x h' = sideMatching U x h := by
  apply matching_ext; intro s
  change ((matching (toggle U x) (singleton x) h').mate (atSide x s)).side =
    ((matching U (singleton x) h).mate (atSide x s)).side
  rw [segment_matching_transport U (toggle U x) (singleton x) (toggle_outside U x) h h']

/-- Genuine two-arc cell switch: singleton counts are exactly 1→2 or 2→1. -/
theorem singleton_surgery (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) :
    (Split U x ∧ affectedCount U (singleton x) = 1 ∧ affectedCount (toggle U x) (singleton x) = 2) ∨
    (Join U x ∧ affectedCount U (singleton x) = 2 ∧ affectedCount (toggle U x) (singleton x) = 1) := by
  let h' := termination_transport U (toggle U x) (singleton x) (toggle_outside U x) h
  obtain ⟨s,hs⟩ := singleton_segments_are_tile U x h
  have hs' : sideMatching (toggle U x) x h' = s.matching := (toggle_side_matching U x h h').trans hs
  have old := singleton_count U x h
  have new := singleton_count (toggle U x) x h'
  have a := split_iff_segments_different U x h s hs
  have b := split_iff_segments_different (toggle U x) x h' s hs'
  rw [toggle_at] at b
  have choices : (s ≠ U x ↔ s = (U x).switch) := by cases s <;> cases U x <;> decide
  rcases old with ⟨split,one⟩ | ⟨join,two⟩
  · have notSplit : ¬ Split (toggle U x) x := fun hb => (b.mp hb) (choices.mp (a.mp split))
    rcases new with ⟨hb,_⟩ | ⟨_,two'⟩
    · exact False.elim (notSplit hb)
    · exact Or.inl ⟨split,one,two'⟩
  · have he : s = U x := Classical.byContradiction (fun hn => join (a.mpr hn))
    have split' : Split (toggle U x) x := b.mpr (by rw [he]; cases U x <;> decide)
    rcases new with ⟨_,one'⟩ | ⟨hb,_⟩
    · exact Or.inr ⟨join,two,one'⟩
    · exact False.elim (hb split')

/-- Exact four-port connectivity patterns: one class, or the two current tile arcs. -/
theorem four_port_patterns (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) (p q : Side) :
    U.CurveConnected ⟨x,p⟩ ⟨x,q⟩ ↔ Split U x ∨ tileLabel (U x) p = tileLabel (U x) q := by
  obtain ⟨s,hs⟩ := singleton_segments_are_tile U x h
  rw [singleton_curve_connectivity U x h,singleton_graph_eq U x h s hs,tile_connectivity,
    split_iff_segments_different U x h s hs]

theorem opposite_criteria_equivalent (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) :
    Split U x ↔ U.CurveConnected ⟨x,.east⟩ ⟨x,.west⟩ := by
  rw [four_port_patterns U x h]
  cases U x <;> simp [tileLabel]

def entrySides (x : Cell) : Side × Side := if oddColour x then (.east,.west) else (.north,.south)
theorem entry_sides (x : Cell) : isEntry ⟨x,(entrySides x).1⟩ = true ∧
    isEntry ⟨x,(entrySides x).2⟩ = true := by
  cases hc : oddColour x <;> simp [entrySides,isEntry,hc]
theorem split_iff_entry_sides_connected (U : Configuration) (x : Cell) (h : Terminates U (singleton x)) :
    Split U x ↔ U.CurveConnected ⟨x,(entrySides x).1⟩ ⟨x,(entrySides x).2⟩ := by
  cases hc : oddColour x
  · simp only [entrySides,hc,Bool.false_eq_true,ite_false]; rfl
  · simp only [entrySides,hc,ite_true]
    exact opposite_criteria_equivalent U x h

/-- This matching is an abstract warning example, excluded by Truchet orientation. -/
def oppositeMatching : PerfectMatching Side := ⟨Side.opposite,Side.opposite_involutive,Side.opposite_ne⟩
def neutralGraph (t : Tile) : AlternatingGraph Side := ⟨oppositeMatching,t.matching⟩
theorem neutral_connected (t : Tile) (p q : Side) : (neutralGraph t).Connected p q := by
  have period : ∀ p, (neutralGraph t).power 2 p = p := by intro p; cases t <;> cases p <;> decide
  have members : ∀ p q,
      (∃ i : Fin 2, (neutralGraph t).power i.val p = q) ∨
      (∃ i : Fin 2, (neutralGraph t).power i.val ((neutralGraph t).segment.mate p) = q) := by
    intro p q; cases t <;> cases p <;> cases q <;> decide
  rw [AlternatingGraph.connected_iff_two_orbits,
    AlternatingGraph.orbit_iff_period_representatives _ (by decide) (period p),
    AlternatingGraph.orbit_iff_period_representatives _ (by decide) (period _)]
  exact members p q
theorem abstract_neutral_count (t : Tile) : HasCardinality (neutralGraph t).Component 1 :=
  ⟨Examples.quotientClassification _ (fun _ => 0) (fun _ => .north)
    (fun p q => ⟨fun _ => rfl,fun _ => neutral_connected t p q⟩) (by decide)⟩
theorem abstract_neutral_switch : HasCardinality (neutralGraph .neSw).Component 1 ∧
    HasCardinality (neutralGraph .nwSe).Component 1 := ⟨abstract_neutral_count _,abstract_neutral_count _⟩
end TurmiteLean.LocalSurgery
