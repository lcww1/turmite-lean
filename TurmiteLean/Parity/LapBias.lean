import TurmiteLean.Parity.LapPrefixRanges
import TurmiteLean.Parity.AxisHistory
import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.VisitedSet

/-! The parity of an outgoing edge's counter just before its use is the
parity of the canonical lap. Alternating line drift consequently telescopes,
including for gaps opening or closing partway through a lap. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

private def departure (w : WalkerState) : LatticeHalfEdge := ⟨w.cell, exitSide w⟩

/-- An edge used on lap i still has its opening count at the moment of use.
The whole lap adds at most one to that count. -/
private theorem crossing_at_opening (σ : SymbolField) (hb : BlockAligned σ) (i t : Nat)
    (lo : returnTime σ hb.finiteRotorSupport i ≤ t)
    (hi : t < returnTime σ hb.finiteRotorSupport (i+1)) :
    (W σ t).counters (departure (W σ t)) =
      (W σ (returnTime σ hb.finiteRotorSupport i)).counters (departure (W σ t)) ∧
    OnGamma (lapIter i σ) (departure (W σ t)) := by
  let p := departure (W σ t)
  let T := returnTime σ hb.finiteRotorSupport
  have before := W_counters_mono σ p lo
  have after := W_counters_mono σ p (show t+1 ≤ T (i+1) from hi)
  have stepCount : (W σ (t+1)).counters p = (W σ t).counters p + 1 := by
    change (step (W σ t)).counters p = _
    simp [step,p,departure]
  have lapCount : (W σ (T (i+1))).counters p =
      (W σ (T i)).counters p + gammaIndicator (lapIter i σ) p := by
    unfold T
    rw [W_returnTime_counters σ hb, W_returnTime_counters σ hb, countersIter_succ']
    rfl
  change (W σ (T i)).counters p ≤ _ at before
  have once := gammaIndicator_le_one (lapIter i σ) p
  have used : OnGamma (lapIter i σ) p := by
    apply Classical.byContradiction
    intro h
    rw [gammaIndicator_of_not _ _ h] at lapCount
    omega
  exact ⟨by change (W σ t).counters p = (W σ (T i)).counters p; omega, used⟩

/-- The lap parity is the parity of the departure edge just before the move. -/
theorem crossing_parity_at_step (σ : SymbolField) (hb : BlockAligned σ) (i t : Nat)
    (lo : returnTime σ hb.finiteRotorSupport i ≤ t)
    (hi : t < returnTime σ hb.finiteRotorSupport (i+1)) :
    (W σ t).counters ⟨(W σ t).cell,exitSide (W σ t)⟩ % 2 = i % 2 := by
  obtain ⟨eq,used⟩ := crossing_at_opening σ hb i t lo hi
  have label := history_constant_on_curve σ hb i used
  rw [history_origin_label σ hb] at label
  change (W σ t).counters (departure (W σ t)) % 2 = _
  rw [eq]
  exact label.symm

/-- A first departure can occur only on an even-indexed lap, starting at lap 0. -/
theorem discovery_even_lap (σ : SymbolField) (hb : BlockAligned σ) (i t : Nat)
    (lo : returnTime σ hb.finiteRotorSupport i ≤ t)
    (hi : t < returnTime σ hb.finiteRotorSupport (i+1))
    (fresh : (W σ t).visited (W σ t).cell = false) : i % 2 = 0 := by
  have hz := history_unvisited σ hb i _ (unvisited_of_le σ lo _ fresh) (exitSide (W σ t))
  have label := history_constant_on_curve σ hb i (crossing_at_opening σ hb i t lo hi).2
  rw [history_origin_label σ hb] at label
  exact label.trans hz

def alternatingSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

private def port (e : Event) : LatticeHalfEdge := ⟨e.1,e.2⟩

/-- Count odd positive edges and even negative edges. The offset on the
negative edges puts the potential between zero and the number of exits. -/
private def bit (w : WalkerState) (e : Event) : Int :=
  let b : Int := (w.counters (port e) % 2 : Nat)
  if directionSign e.2 = 1 then b else 1-b

private def potential (k : LineKey) (U : List Event) (w : WalkerState) :=
  (U.map (fun e => if axisKey e = k then bit w e else 0)).sum

def exitCapacity (k : LineKey) (U : List Event) := (U.map axisKey).count k

private theorem potential_bounds (k : LineKey) (U : List Event) (w : WalkerState) :
    0 ≤ potential k U w ∧ potential k U w ≤ (exitCapacity k U : Int) := by
  induction U with
  | nil => simp [potential,exitCapacity]
  | cons e es ih =>
    have h : 0 ≤ bit w e ∧ bit w e ≤ 1 := by unfold bit; dsimp; split <;> omega
    by_cases eq : axisKey e = k <;>
      simp [potential,exitCapacity,eq] at ih ⊢ <;> omega

private theorem outgoing (σ : SymbolField) (t : Nat) :
    TruchetOrientation.isEntry (departure (W σ t)) = false := by
  unfold departure
  rw [exit_eq_internal _ (arrival_W σ t),TruchetOrientation.internal_entry,
      (arrival_iff_isEntry _).mp (arrival_W σ t)]
  rfl

private theorem physical_ports (σ : SymbolField) (a n : Nat) (e : Event)
    (mem : e ∈ trace σ a n) : TruchetOrientation.isEntry (port e) = false := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have h := VisitOrder.trace_at σ a n i _ ((List.getElem?_eq_getElem hi).trans (congrArg some eq))
  rw [← h]
  exact outgoing σ _

private theorem exit_update (σ : SymbolField) (t : Nat) (c : Cell) (d : Side)
    (out : entryB (oddColour c) d = false) :
    (W σ (t+1)).counters ⟨c,d⟩ = (W σ t).counters ⟨c,d⟩ +
      if (W σ t).cell = c ∧ exitSide (W σ t) = d then 1 else 0 := by
  have ne : (⟨c,d⟩ : LatticeHalfEdge) ≠ cross (departure (W σ t)) := by
    intro h
    rw [← isEntry_eq,h,TruchetOrientation.cross_entry,outgoing σ t] at out
    contradiction
  change _ + (if (⟨c,d⟩ : LatticeHalfEdge) = departure (W σ t) ∨
    (⟨c,d⟩ : LatticeHalfEdge) = cross (departure (W σ t)) then 1 else 0) = _
  simp only [ne,or_false]
  simp only [departure,HalfEdge.mk.injEq,eq_comm]
  rfl

private theorem potential_step (σ : SymbolField) (hb : BlockAligned σ) (i t : Nat)
    (lo : returnTime σ hb.finiteRotorSupport i ≤ t)
    (hi : t < returnTime σ hb.finiteRotorSupport (i+1))
    (k : LineKey) (U : List Event) (nd : U.Nodup)
    (ports : ∀ e ∈ U, TruchetOrientation.isEntry (port e) = false) :
    let x := ((W σ t).cell,exitSide (W σ t))
    potential k U (W σ (t+1)) = potential k U (W σ t) +
      if x ∈ U then alternatingSign i * net k [x] else 0 := by
  let w := W σ t
  let x := (w.cell,exitSide w)
  have one (e : Event) (he : TruchetOrientation.isEntry (port e) = false) :
      (step w).counters (port e) = w.counters (port e) + if x = e then 1 else 0 := by
    obtain ⟨c,d⟩ := e
    have h := exit_update σ t c d he
    simpa only [x,w,port,Prod.mk.injEq,W_succ] using h
  have changeBit : bit (step w) x = bit w x + alternatingSign i * directionSign x.2 := by
    have h := crossing_parity_at_step σ hb i t lo hi
    change w.counters (port x) % 2 = i % 2 at h
    have sign : directionSign x.2 = 1 ∨ directionSign x.2 = -1 := by cases x.2 <;> decide
    unfold bit
    rw [one x (outgoing σ t)]
    rcases sign with s | s <;> simp [s,alternatingSign] <;> split <;> omega
  change potential k U (step w) = potential k U w + if x ∈ U then alternatingSign i * net k [x] else 0
  induction U with
  | nil => simp [potential]
  | cons e es ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    have tail := ih distinct (fun f h => ports f (by simp [h]))
    by_cases eq : x = e
    · subst e
      by_cases key : axisKey x = k <;>
        simp [potential,absent,net,key,changeBit] at tail ⊢ <;> omega
    · have same : bit (step w) e = bit w e := by
        unfold bit
        rw [one e (ports e (by simp))]
        simp [eq]
      simp [potential,eq,same] at tail ⊢
      omega

/-- Choose between every physical prefix and only the segment endpoints. -/
def increments (sampled : Bool) (k : LineKey) (b : List Event) : List Int :=
  if sampled then [net k b] else charges k b

/-- A coefficient per canonical lap. The first piece has absolute index i. -/
def series (weight : Nat → Int) (sampled : Bool) (k : LineKey) (i : Nat) :
    List (List Event) → List Int
  | [] => []
  | b :: bs => (increments sampled k b).map (weight i * ·) ++ series weight sampled k (i+1) bs

private def Contained (cap : Nat) (start : Int) (xs : List Int) : Prop :=
  0 ≤ start + (bounds xs).1 ∧ start + (bounds xs).2 ≤ (cap : Int)

private theorem contained_append (cap : Nat) (start : Int) (xs ys : List Int)
    (left : Contained cap start xs) (right : Contained cap (start+xs.sum) ys) :
    Contained cap start (xs++ys) := by
  simp only [Contained,bounds_append] at *
  omega

private theorem contained_empty (k : LineKey) (U : List Event) (w : WalkerState) :
    Contained (exitCapacity k U) (potential k U w) [] := by
  simpa [Contained,bounds] using potential_bounds k U w

private theorem piece_potential (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey)
    (U : List Event) (nd : U.Nodup)
    (ports : ∀ e ∈ U, TruchetOrientation.isEntry (port e) = false)
    (i a n : Nat) (lo : returnTime σ hb.finiteRotorSupport i ≤ a)
    (hi : a+n ≤ returnTime σ hb.finiteRotorSupport (i+1))
    (sub : trace σ a n ⊆ U) :
    let xs := (charges k (trace σ a n)).map (alternatingSign i * ·)
    let u := potential k U (W σ a)
    u + xs.sum = potential k U (W σ (a+n)) ∧ Contained (exitCapacity k U) u xs := by
  induction n generalizing a with
  | zero => rw [trace]; exact ⟨Int.add_zero _,contained_empty _ _ _⟩
  | succ n ih =>
    rw [trace] at sub ⊢
    have first := potential_step σ hb i a lo (by omega) k U nd ports
    dsimp only at first
    rw [ite_eq_left (sub (by simp))] at first
    have tail := ih (a+1) (by omega) (by omega) (fun _ h => sub (by simp [h]))
    have start := potential_bounds k U (W σ a)
    simp only [charges,List.map_cons,List.sum_cons,Contained,bounds,
      show a+1+n = a+(n+1) by omega] at tail ⊢
    omega

private theorem read_potential (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey)
    (U : List Event) (nd : U.Nodup)
    (ports : ∀ e ∈ U, TruchetOrientation.isEntry (port e) = false)
    (i a n : Nat) (lo : returnTime σ hb.finiteRotorSupport i ≤ a)
    (hi : a+n ≤ returnTime σ hb.finiteRotorSupport (i+1))
    (sub : trace σ a n ⊆ U) (sampled : Bool) :
    let xs := (increments sampled k (trace σ a n)).map (alternatingSign i * ·)
    let u := potential k U (W σ a)
    u + xs.sum = potential k U (W σ (a+n)) ∧ Contained (exitCapacity k U) u xs := by
  have step := piece_potential σ hb k U nd ports i a n lo hi sub
  cases sampled
  · exact step
  have sum (ds : List Int) : (ds.map (alternatingSign i * ·)).sum = alternatingSign i * ds.sum := by
    induction ds <;> simp_all only [List.map_nil,List.sum_nil,Int.mul_zero,List.map_cons,
      List.sum_cons,Int.mul_add]
  dsimp only at step
  rw [sum,charge_sum] at step
  have := potential_bounds k U (W σ a)
  have := potential_bounds k U (W σ (a+n))
  simp only [increments,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Contained,bounds]
  omega

/-- The canonical number of the lap containing the departure at physical time a. -/
noncomputable def lapIndex (σ : SymbolField) (hb : BlockAligned σ) (a : Nat) :=
  (clock_in_lap σ hb a).choose

theorem lapIndex_at_return (σ : SymbolField) (hb : BlockAligned σ) (i : Nat) :
    lapIndex σ hb (returnTime σ hb.finiteRotorSupport i) = i := by
  let j := lapIndex σ hb (returnTime σ hb.finiteRotorSupport i)
  let T := returnTime σ hb.finiteRotorSupport
  have h : T j ≤ T i ∧ T i < T (j+1) := (clock_in_lap σ hb (T i)).choose_spec
  change j = i
  rcases Nat.lt_trichotomy j i with lt | eq | gt
  · have hle : T (j+1) ≤ T i := by
      rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from lt) with e | l
      · exact Nat.le_of_eq (congrArg T e)
      · exact Nat.le_of_lt (returnTime_lt_of_lt σ hb.finiteRotorSupport l)
    omega
  · exact eq
  · exact False.elim (Nat.not_lt_of_le h.1 (returnTime_lt_of_lt σ hb.finiteRotorSupport gt))

private theorem alternating_contained (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey)
    (U : List Event) (nd : U.Nodup)
    (ports : ∀ e ∈ U, TruchetOrientation.isEntry (port e) = false)
    (sampled : Bool) (a n : Nat) (sub : trace σ a n ⊆ U) :
    Contained (exitCapacity k U) (potential k U (W σ a))
      (series alternatingSign sampled k (lapIndex σ hb a) (lapPartition σ hb a n)) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rw [lapPartition]
    by_cases hn : n = 0
    · rw [dite_eq_left hn]
      exact contained_empty _ _ _
    rw [dite_eq_right hn]
    let i := lapIndex σ hb a
    let T := returnTime σ hb.finiteRotorSupport
    let q := nextCut σ hb a n
    have hi : T i ≤ a ∧ a < T (i+1) := (clock_in_lap σ hb a).choose_spec
    have cut : q = min n (T (i+1)-a) := rfl
    have hq : q ≤ n := by omega
    have split : trace σ a q ++ trace σ (a+q) (n-q) = trace σ a n := by
      rw [← trace_append, Nat.add_sub_of_le hq]
    rw [← split] at sub
    have head := read_potential σ hb k U nd ports i a q hi.1 (by change a+q ≤ T (i+1); omega)
      (fun e h => sub (List.mem_append_left _ h)) sampled
    dsimp only at head ⊢
    rw [series]
    apply contained_append _ _ _ _ head.2
    rw [head.1]
    by_cases done : n-q = 0
    · change Contained _ _ (series _ _ _ _ (lapPartition σ hb (a+q) (n-q)))
      rw [done,lapPartition,dite_eq_left rfl]
      exact contained_empty _ _ _
    have next : lapIndex σ hb (a+q) = i+1 := by
      rw [show a+q = T (i+1) by omega]
      exact lapIndex_at_return σ hb _
    have tail := ih (n-q) (by omega) (a+q) (fun e h => sub (List.mem_append_right _ h))
    rw [next] at tail
    exact tail

/-- The alternating prefix range costs at most one unit per distinct directed
exit on a line, independently of the number of times each exit is reused. -/
theorem alternating_range_le_exits (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey)
    (sampled : Bool) (a n : Nat) :
    width (series alternatingSign sampled k (lapIndex σ hb a) (lapPartition σ hb a n)) ≤
      exitCapacity k (trace σ a n).eraseDups := by
  let U := (trace σ a n).eraseDups
  have mem (e : Event) : e ∈ U ↔ e ∈ trace σ a n := by simp [U]
  have h := alternating_contained σ hb k U (distinct_keys _)
    (fun e he => physical_ports σ a n e ((mem e).mp he)) sampled a n (fun e he => (mem e).mpr he)
  have := bounds_zero (series alternatingSign sampled k (lapIndex σ hb a) (lapPartition σ hb a n))
  change _ ≤ exitCapacity k U
  unfold Contained at h
  unfold width
  omega

/-- Retain exactly one parity of lap indices. -/
def selectParity (odd : Bool) (i : Nat) : Int := if i % 2 = odd.toNat then 1 else 0

/-- At each prefix the unweighted count is twice the odd count plus the
alternating count, or twice the even count minus the alternating count. -/
private def Enclosed (odd : Bool) (xs ys zs : List Int) : Prop :=
  2 * (bounds ys).1 + (if odd then (bounds zs).1 else -(bounds zs).2) ≤ (bounds xs).1 ∧
  (bounds xs).2 ≤ 2 * (bounds ys).2 + (if odd then (bounds zs).2 else -(bounds zs).1)

private theorem enclose_cons (odd : Bool) (i : Nat) (x : Int) (xs ys zs : List Int)
    (h : Enclosed odd xs ys zs) :
    Enclosed odd (x::xs) (selectParity odd i * x :: ys) (alternatingSign i * x :: zs) := by
  have cases' : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases cases' with even | odd' <;> cases odd <;>
    simp [Enclosed,bounds,selectParity,alternatingSign, *] at h ⊢ <;> omega

private theorem enclose_series (odd sampled : Bool) (k : LineKey) (i : Nat) (bs : List (List Event)) :
    Enclosed odd (bs.flatMap (increments sampled k)) (series (selectParity odd) sampled k i bs)
      (series alternatingSign sampled k i bs) := by
  induction bs generalizing i with
  | nil => simp [Enclosed,series,bounds]
  | cons b bs ih =>
    rw [List.flatMap_cons,series,series]
    induction increments sampled k b with
    | nil => exact ih (i+1)
    | cons d ds tail => exact enclose_cons odd i d _ _ _ tail

theorem range_le_one_parity (odd sampled : Bool) (k : LineKey) (i : Nat) (bs : List (List Event)) :
    width (bs.flatMap (increments sampled k)) ≤
      2 * width (series (selectParity odd) sampled k i bs) +
      width (series alternatingSign sampled k i bs) := by
  have h := enclose_series odd sampled k i bs
  have := bounds_zero (bs.flatMap (increments sampled k))
  have := bounds_zero (series (selectParity odd) sampled k i bs)
  have := bounds_zero (series alternatingSign sampled k i bs)
  unfold width
  unfold Enclosed at h
  split at h <;> omega

def streamRange (weight : Nat → Int) (sampled : Bool) (ks : List LineKey) (i : Nat)
    (bs : List (List Event)) := (ks.map (fun k => width (series weight sampled k i bs))).sum

theorem alternating_total_le_exits (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (a n : Nat) (sampled : Bool) :
    streamRange alternatingSign sampled ks (lapIndex σ hb a) (lapPartition σ hb a n) ≤
      (trace σ a n).eraseDups.length := by
  let U := (trace σ a n).eraseDups
  have bound (K : List LineKey) :
      streamRange alternatingSign sampled K (lapIndex σ hb a) (lapPartition σ hb a n) ≤
        (K.map (fun k => exitCapacity k U)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k ks ih => exact Nat.add_le_add (alternating_range_le_exits σ hb k sampled a n) ih
  exact Nat.le_trans (bound ks) (distinct_counts_total axisKey U ks nd)

theorem total_le_one_parity (odd sampled : Bool) (ks : List LineKey) (i : Nat) (bs : List (List Event)) :
    (if sampled then boundaryRange ks bs else totalRange ks bs.flatten) ≤
      2 * streamRange (selectParity odd) sampled ks i bs +
      streamRange alternatingSign sampled ks i bs := by
  have one (k : LineKey) : width (bs.flatMap (increments sampled k)) =
      if sampled then width (drifts k bs) else prefixRange k bs.flatten := by
    cases sampled
    · rw [← physical_width]
      simp [List.flatMap_def,charges,List.map_flatten]
      rfl
    · have eq : bs.flatMap (increments true k) = drifts k bs := by
        induction bs with
        | nil => rfl
        | cons b bs ih => rw [List.flatMap_cons,ih]; rfl
      rw [eq]; rfl
  induction ks with
  | nil => simp [streamRange,boundaryRange,totalRange]
  | cons k ks ih =>
    have h := range_le_one_parity odd sampled k i bs
    rw [one] at h
    cases sampled <;> simp only [Bool.false_eq_true,ite_false,ite_true,streamRange,boundaryRange,
      totalRange,List.map_cons,List.sum_cons] at ih h ⊢ <;> omega

/-- On genuine intervals one parity of physical traffic suffices. The
discrepancy allowance uses distinct exits, even if reused on many laps. -/
theorem physical_one_parity_bound (σ : SymbolField) (hb : BlockAligned σ) (ks : List LineKey)
    (nd : ks.Nodup) (a n : Nat) (odd : Bool) :
    totalRange ks (trace σ a n) ≤
      2 * streamRange (selectParity odd) false ks (lapIndex σ hb a) (lapPartition σ hb a n) +
      (trace σ a n).eraseDups.length := by
  have h := total_le_one_parity odd false ks (lapIndex σ hb a) (lapPartition σ hb a n)
  simp only [Bool.false_eq_true,ite_false,(partition_spec σ hb a n).1] at h
  exact Nat.le_trans h (Nat.add_le_add_left (alternating_total_le_exits σ hb ks nd a n false) _)

/-- The sampled weighted streams depend only on single passes. -/
theorem sampled_singles (σ : SymbolField) (hb : BlockAligned σ) (weight : Nat → Int)
    (k : LineKey) (i : Nat) (bs : List (List Event)) (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    series weight true k i bs = series weight true k i (bs.map singleExits) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,series,series,ih (i+1) (fun t h => pieces t (by simp [h]))]
    simp only [increments,ite_true,lap_drift_single σ hb k b (pieces b (by simp))]

/-- A one-parity bound using only per-piece single-pass drifts of that parity. -/
def oneParityBudget (odd : Bool) (ks : List LineKey) (i : Nat) (bs : List (List Event)) :=
  (ks.map (fun k =>
    let ds := series (selectParity odd) true k i (bs.map singleExits)
    max (rises ds) (falls ds))).sum

theorem physical_single_pass_bound (σ : SymbolField) (hb : BlockAligned σ)
    (ks : List LineKey) (a n : Nat) (odd : Bool) :
    let bs := lapPartition σ hb a n
    let i := lapIndex σ hb a
    totalRange ks (trace σ a n) ≤
      2 * oneParityBudget odd ks i bs + streamRange alternatingSign true ks i bs +
      2 * (ks.map (fun k => maxMinority k bs)).sum := by
  let bs := lapPartition σ hb a n
  let i := lapIndex σ hb a
  have ⟨flat,pieces⟩ := partition_spec σ hb a n
  have h := total_le_one_parity odd true ks i bs
  have lim (K : List LineKey) :
      streamRange (selectParity odd) true K i bs ≤ oneParityBudget odd K i bs := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      apply Nat.add_le_add _ ih
      dsimp only
      rw [sampled_singles σ hb (selectParity odd) k i bs pieces]
      let ds := series (selectParity odd) true k i (bs.map singleExits)
      have := word_bounds ds
      have := bounds_zero ds
      change width ds ≤ max (rises ds) (falls ds)
      unfold width
      omega
  have mid := total_range_le_boundary ks bs
  change bs.flatten = _ at flat
  rw [flat] at mid
  have := lim ks
  simp only [ite_true] at h
  change _ ≤ 2*oneParityBudget odd ks i bs + streamRange alternatingSign true ks i bs +
    2*(ks.map (fun k => maxMinority k bs)).sum
  omega

/-! ## Two successive reads at the same site -/

private theorem exit_cases (b : Bool) (d e : Side) (hd : entryB b d = false)
    (he : entryB b e = false) : e = d ∨ e = d.opposite := by
  cases b <;> cases d <;> cases e <;> revert hd he <;> decide

private theorem exit_parity (σ : SymbolField) (hb : BlockAligned σ) (t : Nat)
    (c : Cell) (d : Side) (out : entryB (oddColour c) d = false) :
    ((W σ t).counters ⟨c,d⟩ + (W σ t).counters ⟨c,d.opposite⟩) % 2 =
      ((W σ t).symbols c).val % 2 := by
  have other : entryB (oddColour c) d.opposite = false := by
    revert out
    cases oddColour c <;> cases d <;> decide
  have diff : d ≠ d.opposite := by cases d <;> decide
  induction t with
  | zero =>
    change 0 = (σ c).val%2
    exact (congrArg Fin.val (hb.even c)).symm
  | succ t ih =>
    rw [exit_update σ t c d out, exit_update σ t c d.opposite other]
    change _ = (if c = (W σ t).cell then (W σ t).symbols c + 1 else (W σ t).symbols c).val % 2
    by_cases here : (W σ t).cell = c
    · have e := outgoing σ t
      change entryB (oddColour (W σ t).cell) (exitSide (W σ t)) = false at e
      rw [here] at e
      have tick (v : Symbol) : (v+1).val%2 = (v.val+1)%2 := by revert v; decide
      rcases exit_cases _ _ _ out e with h | h <;>
        simp [here,h,diff,Ne.symm diff,tick] <;> omega
    · simp [here,Ne.symm here,ih]

/-- Pair two consecutive departures at one site starting in phase 0 or 2.
They reinforce exactly for an odd separation in lap indices. This includes
zero separation, when the two exits of one double pass cancel. -/
theorem aligned_pair_law (σ : SymbolField) (hb : BlockAligned σ) (a b : Nat)
    (lt : a < b) (same : (W σ b).cell = (W σ a).cell)
    (next : ∀ t, a < t → t < b → (W σ t).cell ≠ (W σ a).cell)
    (phase : parity ((W σ a).symbols (W σ a).cell) = 0) :
    exitSide (W σ b) =
      if lapIndex σ hb a % 2 = lapIndex σ hb b % 2 then (exitSide (W σ a)).opposite
      else exitSide (W σ a) := by
  let c := (W σ a).cell
  let d := exitSide (W σ a)
  have hd : entryB (oddColour c) d = false := outgoing σ a
  have he : entryB (oddColour c) (exitSide (W σ b)) = false := by
    have := outgoing σ b
    change entryB (oddColour (W σ b).cell) (exitSide (W σ b)) = false at this
    rw [same] at this
    exact this
  have persist (e : Side) (out : entryB (oddColour c) e = false) :
      (W σ b).counters ⟨c,e⟩ = (W σ a).counters ⟨c,e⟩ + if d = e then 1 else 0 := by
    have still (t : Nat) (l : a+1 ≤ t) (u : t ≤ b) :
        (W σ t).counters ⟨c,e⟩ = (W σ (a+1)).counters ⟨c,e⟩ := by
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases eqa : t = a
        · rw [eqa]
        rw [exit_update σ t c e out, ih (by omega) (by omega)]
        have ne : (W σ t).cell ≠ c := next t (by omega) (by omega)
        simp [ne]
    rw [still b lt (Nat.le_refl _),exit_update σ a c e out]
    simp [c,d]
  have base (t : Nat) := crossing_parity_at_step σ hb (lapIndex σ hb t) t
    (clock_in_lap σ hb t).choose_spec.1 (clock_in_lap σ hb t).choose_spec.2
  have first : (W σ a).counters ⟨c,d⟩ % 2 = lapIndex σ hb a % 2 := base a
  have last := base b
  rw [same] at last
  have parityEq := exit_parity σ hb a c d hd
  have even : ((W σ a).symbols c).val % 2 = 0 := congrArg Fin.val phase
  change exitSide (W σ b) = if _ then d.opposite else d
  have neq : d ≠ d.opposite := by cases d <;> decide
  rcases exit_cases _ _ _ hd he with h | h
  · rw [h,persist _ hd,ite_eq_left rfl] at last
    rw [h,ite_eq_right (by omega)]
  · rw [h,persist _ (h ▸ he : entryB (oddColour c) d.opposite = false),ite_eq_right neq] at last
    rw [h,ite_eq_left (by omega)]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
