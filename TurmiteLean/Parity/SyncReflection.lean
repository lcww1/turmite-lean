import TurmiteLean.Parity.SyncWitness

/-! A second way to certify destinations. A trip starting on a complete
lap cannot outlast it. Each of its destinations then has a reflected
visit inside the gap, even if the two rings are asymmetric. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

def FullStart (σ : SymbolField) (hb : BlockAligned σ) (a n s : Nat) :=
  ∃ i, a ≤ returnTime σ hb.finiteRotorSupport i ∧
    returnTime σ hb.finiteRotorSupport i ≤ s ∧
    s < returnTime σ hb.finiteRotorSupport (i+1) ∧
    returnTime σ hb.finiteRotorSupport (i+1) ≤ a+n

/-- The mirror site is allowed to have count zero in this test. -/
def Available (N : Cell → Nat) (z : Cell) :=
  N z ≤ 32 ∧ ¬ Boundary N z ∧ ∃ y, Boundary N y ∧ Adjacent y z

private theorem heavy_origin {N : Cell → Nat} {z : Cell} (h : Core N z) : Core N (0,0) := by
  induction h with
  | root high => exact .root high
  | step _ _ _ ih => exact ih

variable {σ : SymbolField} {a n s v : Nat} {z : Cell}

/-- The next return to the origin is a core clock, so the first
return to the core cannot be later. No ring symmetry is used. -/
theorem trip_mate (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (full : FullStart σ hb a n s) (p : Trip σ a n s v) (t : Nat)
    (lo : s < t) (hi : t < v) :
    0 < departureCount σ a n (reflectCell (W σ t).cell) := by
  obtain ⟨i,left,beg,ending,right⟩ := full
  have stop : v ≤ returnTime σ hb.finiteRotorSupport (i+1) := by
    apply Nat.le_of_not_lt
    intro lt
    apply p.absent _ ending lt
    rw [(atOrigin_W_returnTime σ hb (i+1)).1]
    exact heavy_origin p.departs
  rw [returnTime_succ] at stop right
  let T := returnTime σ hb.finiteRotorSupport i
  let L := (stageLap σ hb.finiteRotorSupport i).length
  change a ≤ T at left
  change T ≤ s at beg
  change v ≤ T+L at stop
  change T+L ≤ a+n at right
  let u := T+(L-(t-T+1))
  have m := (mirror_clock σ hb hr i (t-T) (show t-T < L by omega)).1
  change (W σ u).cell = reflectCell (W σ (T+(t-T))).cell at m
  rw [show T+(t-T) = t by omega] at m
  have bounds : a ≤ u ∧ u < a+n := by unfold u; omega
  exact departureCount_pos σ a n _ (u-a) (by omega)
    (by rw [show a+(u-a) = u by omega]; exact m)

theorem near_mate (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (full : FullStart σ hb a n s) (leg : near σ a n s z)
    (free : Available (departureCount σ a n) (reflectCell z)) :
    Second (departureCount σ a n) (reflectCell z) := by
  obtain ⟨v,t,p,l,r,rfl,_⟩ := leg
  exact ⟨trip_mate hb hr full p t (by omega) (by omega),free⟩

abbrev Mate := Cell × Nat

def expanded (cs : List Claim) (ms : List Mate) :=
  cs.map Prod.fst ++ ms.map fun m => reflectCell m.1

/-- This is a site bound. The additional sites need no new trip
reservations. Each selected source has a unique reserved start. -/
theorem paired_area (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (cs : List Claim) (ms : List Mate)
    (valid : ∀ c ∈ cs, Evidence σ a n c)
    (pick : ∀ m ∈ ms, (m.1,[m.2]) ∈ cs)
    (inside : ∀ m ∈ ms, FullStart σ hb a n m.2 ∧
      Available (departureCount σ a n) (reflectCell m.1))
    (fresh : (expanded cs ms).Nodup) :
    cs.length + ms.length ≤ (ring σ a n true).length := by
  classical
  have len : (expanded cs ms).length = cs.length + ms.length := by simp [expanded]
  rw [← len]
  apply fresh.length_le_of_subset
  intro y mem
  have site : Second (departureCount σ a n) y := by
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp l
      obtain ⟨t,_,leg⟩ := (valid _ hc).witness
      exact (near_terminal leg).elim physical_second physical_second
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp r
      obtain ⟨t,slot,leg⟩ := (valid _ (pick m hm)).witness
      have eq : t = m.2 := List.mem_singleton.mp slot
      subst t
      exact near_mate hb hr (inside m hm).1 leg (inside m hm).2
  exact List.mem_filter.mpr ⟨light σ a n _ site.1 site.2.1,by simpa using site⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync


namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync.Witness

def mates : List Mate :=
  [((-4,13),50136902356),((9,-2),50136857390),((11,-5),50136826809)]

def selection (useAnchor : Bool) := if useAnchor then plan else plan.take 81

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 80000 in
theorem extra_checked (useAnchor : Bool) :
    let rs := selection useAnchor
    let cs := rs.map item
    mates.all (fun m => decide ((m.1,[m.2]) ∈ cs)) = true ∧
    (expanded cs mates).Nodup ∧ cs.length + mates.length = (if useAnchor then 86 else 84) ∧
    (useAnchor = false → rs.all (fun r => r.1 != 2) = true) := by
  cases useAnchor <;> refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extra_area (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (useAnchor : Bool)
    (data : ∀ r ∈ selection useAnchor, Input σ a n r)
    (inside : ∀ m ∈ mates, FullStart σ hb a n m.2 ∧
      Available (departureCount σ a n) (reflectCell m.1)) :
    (if useAnchor then 86 else 84) ≤ (ring σ a n true).length := by
  obtain ⟨picked,fresh,size,_⟩ := extra_checked useAnchor
  rw [← size]
  apply paired_area hb hr _ _ _ _ inside fresh
  · intro c hc
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hc
    have orig : r ∈ plan := by
      cases useAnchor
      · exact List.mem_of_mem_take h
      · exact h
    exact sound _ _ _ _ (data _ h) (List.all_eq_true.mp checked.1 r orig)
  · intro m hm
    exact of_decide_eq_true (List.all_eq_true.mp picked m hm)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync.Witness
