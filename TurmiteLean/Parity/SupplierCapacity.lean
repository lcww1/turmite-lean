import TurmiteLean.Parity.SupplierDemand

/-! An unconditional upper bound on heavy demand from the incident
traffic at its suppliers, including opportunities spent on opposition. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

private theorem supported (σ : SymbolField) (a n : Nat) (os : List Offer)
    (S : List Cell) (good : ∀ o ∈ os, Good S o) :
    let rows := active σ a n os
    ∀ o ∈ rows, Good (rows.flatMap Offer.sites).eraseDups o := by
  intro rows o ho
  have sub : o.sites ⊆ (rows.flatMap Offer.sites).eraseDups := by
    intro x hx
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨o,ho,hx⟩)
  obtain ⟨mem,large⟩ := List.mem_filter.mp ho
  obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp mem
  have enough := of_decide_eq_true large
  unfold Offer.demand at enough
  exact ⟨(good orig hm).1.filter _,sub,by dsimp only at *; omega⟩

def capacity (n contacts nearby : Nat) :=
  min (n/2) (min (contacts/3) (contacts + nearby + 1 - n))

/-- Any side may be chosen independently for each supplier, in
particular the neighbour with fewest departures. No assignment or
large-gap assumption is needed. -/
theorem heavy_capacity (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (nd : ks.Nodup) (side : Cell → Side) :
    let bs := lapPartition σ hb a n
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks bs
    let rows := active σ a n os
    let S := (rows.flatMap Offer.sites).eraseDups
    let N := departureCount σ a n
    heavyCost (isLight σ a n) os + opposition rows ≤
      (S.map fun x => capacity (N x) (bs.countP (contact (siteLine x)))
        (N (neighbour x (side x)))).sum := by
  intro bs os rows S N
  have good : ∀ o ∈ rows, Good S o := supported σ a n os _
    (offers_good _ _ (distinct_keys _) _ _)
  rw [← active_value,show active σ a n os = rows from rfl,Older.balance rows S good,
    ← Older.columns rows S (distinct_keys _) good]
  suffices ∀ L : List Cell, (L.map fun x => times x rows).sum ≤
      (L.map fun x => capacity (N x) (bs.countP (contact (siteLine x)))
        (N (neighbour x (side x)))).sum from this S
  intro L
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    have near := supplier_traffic σ hb a n ks nd x _ (show Adjacent x (neighbour x (side x)) from ⟨_,rfl⟩)
    have old := load_bound σ hb (W σ a).symbols (touched (trace σ a n)) ks nd bs
      (partition_spec σ hb a n).2 x
    have flat : bs.flatten = trace σ a n := (partition_spec σ hb a n).1
    rw [flat,trace_count] at old
    have three := three_contacts σ hb a n ks nd x
    have sub := active_times σ a n os x
    change times x rows + N x ≤ bs.countP (contact (siteLine x)) + N (neighbour x (side x)) + 1 at near
    change 3 * times x os ≤ bs.countP (contact (siteLine x)) at three
    have cnt : times x os ≤ N x / 2 := Nat.le_trans old (Nat.min_le_right _ _)
    change times x rows ≤ times x os at sub
    unfold capacity
    omega

/-- If the excess over line contacts exceeds the cutoff plus the
endpoint allowance, every side is in the same heavy component. -/
theorem grow_core (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (nd : ks.Nodup) (x : Cell) :
    let bs := lapPartition σ hb a n
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks bs
    let N := departureCount σ a n
    Core N x → bs.countP (contact (siteLine x)) + 33 < times x (active σ a n os) + N x →
    ∀ z, Adjacent x z → Core N z := by
  intro bs os N core pressure z adj
  have bound := supplier_traffic σ hb a n ks nd x z adj
  change times x (active σ a n os) + N x ≤ bs.countP (contact (siteLine x)) + N z + 1 at bound
  exact .step core adj (by omega)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
