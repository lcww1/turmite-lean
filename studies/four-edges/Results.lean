import Wide

namespace TurmiteLean.Highways.Excursions
open Memory Short

theorem full_width (w : Word) : Predicts w w.turns.length := by
  intro c d h
  have p := h ⟨0,List.length_pos_iff.mpr w.nonempty⟩
  simp only [Nat.add_mod_right]
  simpa only [Nat.add_zero] using p

theorem branches_iff_memory {w : Word} {s : State}
    (mix : Mixed w) (valid : Valid w s) (paint : Painted s) :
    Branches w s ↔ ¬BoundedMemory w s := by
  rw [branches_iff mix valid (full_width w) paint,highway_iff_memory mix valid paint]

theorem wide_iff_deep {w : Word} {s : State}
    (mix : Mixed w) (valid : Valid w s) (paint : Painted s) :
    Wide w s ↔ DeepRead w s :=
  ⟨fun h => deep_read mix valid paint h.no_highway,DeepRead.wide⟩

theorem branches_iff_wide {w : Word} {s : State}
    (mix : Mixed w) (valid : Valid w s) (paint : Painted s) :
    Branches w s ↔ Wide w s :=
  (branches_iff_memory mix valid paint).trans (wide_iff mix valid paint).symm

set_option maxHeartbeats 3000000
theorem width_LRL : Predicts LRL 2 ∧ ¬Predicts LRL 1 := by
  unfold Predicts
  decide +kernel

theorem width_LRR : Predicts LRR 2 ∧ ¬Predicts LRR 1 := by
  unfold Predicts
  decide +kernel

theorem width_LRLL : Predicts LRLL 3 ∧ ¬Predicts LRLL 2 := by
  unfold Predicts
  decide +kernel

theorem width_LRRR : Predicts LRRR 3 ∧ ¬Predicts LRRR 2 := by
  unfold Predicts
  decide +kernel

theorem width_LLLRR : Predicts LLLRR 3 ∧ ¬Predicts LLLRR 2 := by
  unfold Predicts
  decide +kernel

theorem width_LLRRL : Predicts LLRRL 3 ∧ ¬Predicts LLRRL 2 := by
  unfold Predicts
  decide +kernel

theorem width_LLRRR : Predicts LLRRR 3 ∧ ¬Predicts LLRRR 2 := by
  unfold Predicts
  decide +kernel

theorem width_LRRLL : Predicts LRRLL 3 ∧ ¬Predicts LRRLL 2 := by
  unfold Predicts
  decide +kernel

theorem width_LRRRL : Predicts LRRRL 3 ∧ ¬Predicts LRRRL 2 := by
  unfold Predicts
  decide +kernel

theorem width_LRLLRL : Predicts (power LRL 2 (by decide)) 2 ∧ ¬Predicts (power LRL 2 (by decide)) 1 := by
  unfold Predicts
  decide +kernel

theorem width_LRRLRR : Predicts (power LRR 2 (by decide)) 2 ∧ ¬Predicts (power LRR 2 (by decide)) 1 := by
  unfold Predicts
  decide +kernel

theorem width_LRLLLRLL : Predicts (power LRLL 2 (by decide)) 3 ∧ ¬Predicts (power LRLL 2 (by decide)) 2 := by
  unfold Predicts
  decide +kernel

theorem width_LRRRLRRR : Predicts (power LRRR 2 (by decide)) 3 ∧ ¬Predicts (power LRRR 2 (by decide)) 2 := by
  unfold Predicts
  decide +kernel

#print axioms locate
#print axioms forced_by_return
#print axioms closed_of_recurrent
#print axioms unbounded_of_closed
#print axioms branches_iff_memory
#print axioms no_repeat
#print axioms confinement
#print axioms wide_iff
#print axioms wide_iff_deep
#print axioms branches_iff_wide
#print axioms width_LRL
#print axioms width_LRR
#print axioms width_LRLL
#print axioms width_LRRR
#print axioms width_LLLRR
#print axioms width_LLRRL
#print axioms width_LLRRR
#print axioms width_LRRLL
#print axioms width_LRRRL
#print axioms width_LRLLRL
#print axioms width_LRRLRR
#print axioms width_LRLLLRLL
#print axioms width_LRRRLRRR

end TurmiteLean.Highways.Excursions
