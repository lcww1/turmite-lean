import TurmiteLean.Parity.SupplierDemand

/-! A complete lap through a supplier can pay for different boundary
sites by double reads elsewhere on the same lap. No target is required
to have positive count until the two visits force it. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

-- Centre, two read clocks, ring number (1 or 2), destination.
abbrev Site := Cell × Nat × Nat × Nat × Cell
-- Supplier, gap-relative piece, enclosing return clocks, supplier clocks, sites.
abbrev Batch := Cell × Nat × Nat × Nat × Nat × Nat × List Site
-- Inward count, candidates with opening and closing pieces, selected batches.
abbrev Record := Nat × List (Cell × Nat × Nat) × List Batch

def centre (s : Site) := s.1
def target (s : Site) := s.2.2.2.2
def targets (p : Batch) := p.2.2.2.2.2.2.map target

def asOffer (r : Record) : Offer := ⟨r.2.1.map Prod.fst,r.1⟩
def chosen (r : Record) := r.2.2.map Prod.fst
def allBatches (rs : List Record) := rs.flatMap fun r => r.2.2

def window (b e t u : Nat) := decide (b ≤ t ∧ t < u ∧ u < e)

def sideCheck (b e : Nat) : Site → Bool
  | (x,t,u,l,z) => window b e t u && (l == 1 || l == 2) &&
    [Side.north,.east,.south,.west].any (fun d => neighbour x d == z)

def outside (rs : List Record) (j : Nat) :=
  rs.all fun r => r.2.1.all fun (_,k,l) => decide (j < k ∨ l < j)

def batchCheck (a n h : Nat) (rs : List Record) : Batch → Bool
  | (_,j,b,e,t,u,zs) =>
    decide (a < b ∧ e < a+n) && window b e t u && outside rs j &&
    zs.length == h && zs.all (sideCheck b e)

def groupCheck (r : Record) :=
  let o := asOffer r
  decide (o.against < o.sites.length ∧ o.sites.Nodup ∧ (chosen r).Nodup) &&
    (chosen r).all (fun x => o.sites.contains x) && (chosen r).length == o.demand

def Checked (a n h : Nat) (rs : List Record) : Prop :=
  let ps := allBatches rs
  rs.all groupCheck = true ∧ ps.length = h ∧ ps.all (batchCheck a n h rs) = true ∧
    (ps.map fun p => p.2.1).Nodup ∧ (ps.map fun p => p.2.2.1).Nodup ∧
    (ps.flatMap targets).Nodup

/-- The read and membership facts supplied by the physical trace.
The first layer uses a core centre, the second a first-ring centre. -/
def SiteInput (σ : SymbolField) (a n : Nat) : Site → Prop
  | (x,t,u,l,z) =>
    let N := departureCount σ a n
    (W σ t).cell = x ∧ (W σ u).cell = x ∧ N z ≤ 32 ∧
    (if l = 1 then Core N x else Boundary N x ∧ ¬ Boundary N z)

def Input (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) : Batch → Prop
  | (x,_,b,e,t,u,zs) =>
    (∃ i, b = returnTime σ hb.finiteRotorSupport i ∧
      e = returnTime σ hb.finiteRotorSupport (i+1)) ∧
    (W σ t).cell = x ∧ (W σ u).cell = x ∧ ∀ s ∈ zs, SiteInput σ a n s

variable {σ : SymbolField} {hb : BlockAligned σ} {a n h : Nat} {rs : List Record}

theorem choices (good : rs.all groupCheck = true) :
    Draw (rs.map asOffer) ((allBatches rs).map Prod.fst) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    obtain ⟨one,rest⟩ := good
    simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at one
    simp only [allBatches,List.flatMap_cons,List.map_append,List.map_cons]
    apply Draw.cons _ (ih rest)
    refine ⟨one.1.1.2.2,?_,one.2⟩
    intro x hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp one.1.2 x hx)

theorem Checked.draw (ok : Checked a n h rs) :
    Draw (rs.map asOffer) ((allBatches rs).map Prod.fst) ∧ value (rs.map asOffer) = h := by
  have pick := choices ok.1
  exact ⟨pick,by rw [← pick.size,List.length_map,ok.2.1]⟩

private theorem in_window {i b e t u : Nat} {x : Cell}
    (lo : a < b) (hi : e < a+n)
    (left : b = returnTime σ hb.finiteRotorSupport i)
    (right : e = returnTime σ hb.finiteRotorSupport (i+1))
    (pos : window b e t u = true)
    (xt : (W σ t).cell = x) (xu : (W σ u).cell = x) : Twice σ hb a n i x t u := by
  unfold window at pos
  obtain ⟨l,lt,r⟩ := of_decide_eq_true pos
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,lt,by omega,by omega,xt,xu⟩

noncomputable def bothRings (σ : SymbolField) (a n : Nat) :=
  ring σ a n false ++ ring σ a n true

/-- Each chosen lap witnesses two reads at its own supplier.
Every assigned position is visited at a neighbour of a double read. -/
theorem batch_sound (p : Batch) (data : Input σ hb a n p)
    (ok : batchCheck a n h rs p = true) :
    (∃ i, Twice σ hb a n i p.1 p.2.2.2.2.1 p.2.2.2.2.2.1) ∧
    (targets p).length = h ∧ targets p ⊆ bothRings σ a n := by
  classical
  obtain ⟨x,j,b,e,t,u,zs⟩ := p
  obtain ⟨⟨i,left,right⟩,xt,xu,seen⟩ := data
  simp only [batchCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo,hi⟩,pair⟩,_⟩,len⟩,valid⟩ := ok
  refine ⟨⟨i,in_window lo hi left right pair xt xu⟩,by simpa [targets],?_⟩
  intro z hz
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hz
  have side := List.all_eq_true.mp valid s mem
  have info := seen s mem
  obtain ⟨y,l,r,k,w⟩ := s
  obtain ⟨yl,yr,small,place⟩ := info
  simp only [sideCheck,Bool.and_eq_true] at side
  have twin := in_window (hb:=hb) lo hi left right side.1.1 yl yr
  obtain ⟨d,_,hit⟩ := List.any_eq_true.mp side.2
  have adj : Adjacent y w := ⟨d,by simpa using hit⟩
  have pos := twin.positive adj
  have lit := light σ a n w pos small
  change w ∈ ring σ a n false ++ ring σ a n true
  split at place
  · have yes : Boundary (departureCount σ a n) w := ⟨pos,small,y,place,adj⟩
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨lit,by simpa using yes⟩)
  · have yes : Second (departureCount σ a n) w := ⟨pos,small,place.2,y,place.1,adj⟩
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨lit,by simpa using yes⟩)

/-- Count a family of witnessed destinations without counting a
single site twice. This does not need the measured sizes of the rings. -/
theorem packed_area (ok : Checked a n h rs)
    (data : ∀ p ∈ allBatches rs, Input σ hb a n p) :
    h*h ≤ (ring σ a n false).length + (ring σ a n true).length := by
  have valid (p : Batch) (mem : p ∈ allBatches rs) :=
    batch_sound p (data p mem) (List.all_eq_true.mp ok.2.2.1 p mem)
  have len (ps : List Batch) (sub : ps ⊆ allBatches rs) :
      (ps.flatMap targets).length = ps.length * h := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,(valid p (sub (by simp))).2.1,
        ih (fun _ m => sub (List.mem_cons_of_mem _ m)),List.length_cons,Nat.succ_mul,Nat.add_comm]
  have size := len (allBatches rs) (fun _ m => m)
  rw [ok.2.1] at size
  rw [← size,← List.length_append]
  apply ok.2.2.2.2.2.length_le_of_subset
  intro z hz
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hz
  exact (valid _ hp).2.2 mem

/-- Sufficient condition using the actual heavy demand and any independent
area allowance U. Each active record selects h-q of its own suppliers.
Distinct laps may use the same supplier on different records. -/
theorem supplier_square (σ : SymbolField) (hb : BlockAligned σ) (a n U : Nat)
    (ks : List LineKey) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    let H := heavyCost (isLight σ a n) os
    (U < H*H → ∃ rs k, rs.map asOffer = active σ a n os ∧ Checked a n k rs ∧
      ∀ p ∈ allBatches rs, Input σ hb a n p) →
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  intro os H build
  rcases Nat.lt_or_ge U (H*H) with small|big
  · obtain ⟨rs,k,matchRows,ok,data⟩ := build small
    have eq : H = k := by
      unfold H
      rw [← active_value,← matchRows,ok.draw.2]
    rw [eq]
    exact Nat.le_trans (packed_area ok data) (Nat.le_max_right _ _)
  · exact Nat.le_trans big (Nat.le_max_left _ _)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
