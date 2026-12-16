import TurmiteLean.Parity.SupplierTraffic

/-! Count missed contacts and occupied pieces together. A missed contact
forces the other reads into fewer pieces and therefore forces neighbours. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

open Excursion

private def reserve (x : Cell) (p r : List Event) : Nat :=
  if exits x p ≠ [] ∧ exits x r = [] then 1 else 0

private theorem occupied_contact (σ : SymbolField) (hb : BlockAligned σ) (x : Cell)
    (b : List Event) (piece : LapPiece σ hb b) (h : exits x b ≠ []) :
    contact (siteLine x) b = true := by
  obtain ⟨_,_,_,_,rfl⟩ := piece
  obtain ⟨d,mem⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨⟨u,v⟩,atE,test⟩ := List.mem_filterMap.mp mem
  simp at test
  obtain ⟨rfl,rfl⟩ := test
  exact List.any_eq_true.mpr ⟨_,atE,by simp [(physical_key _ _ _ _ atE).symm]⟩

private theorem step (σ : SymbolField) (hb : BlockAligned σ) (x : Cell)
    (p r b : List Event) (piece : LapPiece σ hb b) :
    let k := siteLine x
    let pre := if contact k b then p++r else p
    let post := if contact k b then b else r++b
    let hit := if exits x p ≠ [] ∧ exits x r = [] ∧ exits x b ≠ [] then 1 else 0
    hit + (if occupiedAt x b then 1 else 0) + reserve x pre post ≤
      (if contact k b then 1 else 0) + reserve x p r := by
  intro k pre post hit
  by_cases empty : exits x b = []
  · have join : exits x (r++b) = exits x r := by simp [exits] at empty ⊢; exact empty
    cases tick : contact k b <;>
      simp [pre,post,tick,hit,occupiedAt,reserve,join,empty] <;> (repeat' split) <;> omega
  · have tick : contact k b = true := occupied_contact σ hb x b piece empty
    simp [pre,post,tick,hit,occupiedAt,reserve,empty]
    omega

theorem missed_plus_present (σ : SymbolField) (hb : BlockAligned σ)
    (x : Cell) (bs : List (List Event)) (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    reentries (siteLine x) x [] [] bs + bs.countP (occupiedAt x) ≤
      bs.countP (contact (siteLine x)) := by
  suffices ∀ p r, reentries (siteLine x) x p r bs + bs.countP (occupiedAt x) ≤
      bs.countP (contact (siteLine x)) + reserve x p r by
    simpa [reserve,exits] using this [] []
  induction bs with
  | nil => intro p r; exact Nat.zero_le _
  | cons b bs ih =>
    intro p r
    let k := siteLine x
    have cost := step σ hb x p r b (pieces b (by simp))
    have tail := ih (fun t ht => pieces t (List.mem_cons_of_mem b ht))
      (if contact k b then p++r else p) (if contact k b then b else r++b)
    rw [reentries,List.countP_cons,List.countP_cons]
    unfold k at tail
    dsimp only at cost
    omega

/-- Keep only the heavy options on records with strictly positive
heavy demand. The line opposition is unchanged. -/
def active (σ : SymbolField) (a n : Nat) (os : List Offer) :=
  (os.map fun o => (⟨heavySites σ a n o,o.against⟩ : Offer)).filter fun o => decide (0 < o.demand)

theorem active_value (σ : SymbolField) (a n : Nat) (os : List Offer) :
    value (active σ a n os) = heavyCost (isLight σ a n) os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [active,heavyCost,value,heavySites,List.map_cons,List.filter_cons,
      List.sum_cons,decide_eq_true_eq] at ih ⊢
    split
    · rw [List.map_cons,List.sum_cons,ih]; rfl
    · rename_i h
      simp only [Offer.demand] at h
      omega

theorem active_times (σ : SymbolField) (a n : Nat) (os : List Offer) (x : Cell) :
    times x (active σ a n os) ≤ times x os := by
  induction os with
  | nil => exact Nat.le_refl _
  | cons o os ih =>
    simp only [active,times,List.map_cons,List.filter_cons,List.countP_cons] at ih ⊢
    have sub (h : x ∈ heavySites σ a n o) : x ∈ o.sites := (List.mem_filter.mp h).1
    split <;> simp only [List.countP_cons,decide_eq_true_eq] <;> grind

/-- Actual heavy candidates at x, before cancelling opposition,
charge every neighbour. The line list has no duplicate keys. -/
theorem supplier_traffic (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (nd : ks.Nodup) (x z : Cell) (adj : Adjacent x z) :
    let bs := lapPartition σ hb a n
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks bs
    times x (active σ a n os) + departureCount σ a n x ≤
      bs.countP (contact (siteLine x)) + departureCount σ a n z + 1 := by
  intro bs os
  have pieces := (partition_spec σ hb a n).2
  have occ := missed_plus_present σ hb x bs pieces
  have step := neighbour_count σ hb a n x z adj
  have re := outward_bound σ hb (W σ a).symbols (touched (trace σ a n)) ks nd bs pieces x
  have sub := active_times σ a n os x
  unfold bs at occ re
  unfold os bs at sub ⊢
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
