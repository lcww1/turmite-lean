import TurmiteLean.Parity.OlderReentry

/-! A line contact containing an outward departure cannot also
serve as the missed contact for that site. Count both resources
at once, carrying one bit for a previously visited, now absent site. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

private def credit (c : Cell) (p r : List Event) :=
  if exits c p ≠ [] ∧ exits c r = [] then 1 else 0

private theorem step_cost (σ : SymbolField) (hb : BlockAligned σ) (c : Cell)
    (p r b : List Event) (piece : LapPiece σ hb b) :
    let k := siteLine c
    let pre := if contact k b then p++r else p
    let post := if contact k b then b else r++b
    let hit := if exits c p ≠ [] ∧ exits c r = [] ∧ exits c b ≠ [] then 1 else 0
    hit + launches c b + credit c pre post ≤ (if contact k b then 1 else 0) + credit c p r := by
  intro k pre post hit
  have nd := lap_piece_nodup σ hb b piece
  obtain ⟨_,_,_,_,eq⟩ := piece
  have phys : ∀ e ∈ b, siteLine e.1 = axisKey e := by rw [eq]; exact physical_key σ _ _
  have cap : launches c b ≤ 1 := by
    unfold launches
    by_cases h : outsideSign (siteLine c) ∈ (exits c b).map directionSign
    · rw [once (distinct_signs c b nd phys) h]; omega
    · rw [List.count_eq_zero_of_not_mem h]; omega
  by_cases touched : exits c b = []
  · have nil : launches c b = 0 := by simp [launches,touched]
    have join : exits c (r++b) = exits c r := by simp [exits] at touched ⊢; exact touched
    cases tick : contact k b <;>
      simp [pre,post,tick,hit,nil,credit,join,touched] <;> (repeat' split) <;> omega
  · have tick : contact k b = true := by
      have someSide : ∃ d, d ∈ exits c b := by
        cases h : exits c b with
        | nil => contradiction
        | cons d ds => exact ⟨d,by simp⟩
      obtain ⟨d,hd⟩ := someSide
      obtain ⟨⟨u,v⟩,inside,test⟩ := List.mem_filterMap.mp hd
      simp at test
      obtain ⟨rfl,rfl⟩ := test
      exact List.any_eq_true.mpr ⟨(u,v),inside,by simp [k,(phys _ inside).symm]⟩
    simp [hit,credit,pre,post,tick,touched]
    omega

theorem contact_cost (σ : SymbolField) (hb : BlockAligned σ)
    (c : Cell) (bs : List (List Event)) (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    reentries (siteLine c) c [] [] bs + launches c bs.flatten ≤
      bs.countP (contact (siteLine c)) := by
  suffices ∀ p r, reentries (siteLine c) c p r bs + launches c bs.flatten ≤
      bs.countP (contact (siteLine c)) + credit c p r by
    simpa [credit,exits] using this [] []
  induction bs with
  | nil => intro p r; exact Nat.zero_le _
  | cons b bs ih =>
    intro p r
    let k := siteLine c
    have step := step_cost σ hb c p r b (pieces b (by simp))
    have tail := ih (fun t ht => pieces t (List.mem_cons_of_mem b ht))
      (if contact k b then p++r else p) (if contact k b then b else r++b)
    have add : launches c (b++bs.flatten) = launches c b + launches c bs.flatten := by
      simp [launches,exits]
    rw [reentries,List.flatten_cons,add,List.countP_cons]
    unfold k at tail
    dsimp only at step
    omega

/-- For each offer at c the line must spend at least three contacts.
This applies to the full pool of candidates before assigning opposition. -/
theorem three_contacts (σ : SymbolField) (hb : BlockAligned σ)
    (a n : Nat) (ks : List LineKey) (keys : ks.Nodup) (c : Cell) :
    let bs := lapPartition σ hb a n
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks bs
    3 * times c os ≤ bs.countP (contact (siteLine c)) := by
  intro bs os
  have pieces := (partition_spec σ hb a n).2
  have cost := contact_cost σ hb c bs pieces
  have h := outward_bound σ hb (W σ a).symbols (touched (trace σ a n)) ks keys bs pieces c
  unfold os
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
