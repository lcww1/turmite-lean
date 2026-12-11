import TurmiteLean.Parity.PairedVisitOrder

/-! Exact cost of the two possible line alignments and witnesses supplied by lap geometry. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.VisitOrder

/-- Sign changes among pairs (1,2), (3,4), ... in physical completion order. -/
def pairedChanges : List Int → Nat
  | a :: b :: rest => (if a = b then 0 else 1) + pairedChanges rest
  | _ => 0

/-- Number of equal edges in the sign word. Adjacent edges may share an entry. -/
def equalNeighbors : List Int → Nat
  | a :: b :: rest => (if a = b then 1 else 0) + equalNeighbors (b :: rest)
  | _ => 0

private theorem fixed_cost (xs : List Int) (units : ∀ z ∈ xs, z = 2 ∨ z = -2) :
    adjacentBound xs + 4 * pairedChanges xs = 2 * xs.length := by
  match xs with
  | a :: b :: rest =>
    have ih := fixed_cost rest (fun z hz => units z (by simp [hz]))
    have ha := units a (by simp)
    have hb := units b (by simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [adjacentBound,pairedChanges] <;> omega
  | [a] => rcases units a (by simp) with rfl | rfl <;> decide
  | [] => rfl

/-- Each alignment saves precisely two failures per sign change that it covers.
Taking the cheaper alignment selects the larger of the two change counts.
The result is in the library's exit units (two per failed pair). -/
theorem best_cost_eq_length_sub_changes (xs : List Int) (units : ∀ z ∈ xs, z = 2 ∨ z = -2) :
    bestAdjacent xs + 4 * max (pairedChanges xs) (pairedChanges xs.tail) = 2 * xs.length := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    have h := fixed_cost (a :: rest) units
    have t := fixed_cost rest (fun z hz => units z (by simp [hz]))
    have u : a.natAbs = 2 := by rcases units a (by simp) with rfl | rfl <;> rfl
    simp only [bestAdjacent,List.tail_cons,List.length_cons,u] at *
    omega

private theorem partition_edges (a : Int) (rest : List Int) :
    equalNeighbors (a::rest) + pairedChanges (a::rest) + pairedChanges rest = rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    have h := ih b
    by_cases eq : a = b <;> simp only [equalNeighbors,pairedChanges,eq,ite_true,ite_false,
      List.length_cons] at * <;> omega

/-- For a nonempty line the flexible pair cost is one plus the number of
equal neighbors, less the imbalance between the two parities of sign changes. -/
theorem best_cost_eq_repeats (a : Int) (rest : List Int)
    (units : ∀ z ∈ a::rest, z = 2 ∨ z = -2) :
    let u := pairedChanges (a::rest)
    let v := pairedChanges rest
    bestAdjacent (a::rest) + 2 * (max u v - min u v) = 2 * (1 + equalNeighbors (a::rest)) := by
  have h := best_cost_eq_length_sub_changes (a::rest) units
  have t := partition_edges a rest
  simp only [List.tail_cons,List.length_cons] at h
  dsimp only
  omega

/-- Physical line scores count two exits per positive or negative failed pair. -/
theorem signed_score_counts (ys : List Int) (u : ∀ z ∈ ys, z = 2 ∨ z = -2) :
    ys.length = ys.count 2 + ys.count (-2) ∧
      ys.sum = 2 * (ys.count 2 : Int) - 2 * (ys.count (-2) : Int) := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have h := ih (fun z hz => u z (by simp [hz]))
    rcases u a (by simp) with rfl | rfl <;> simp <;> omega

private theorem abs_sum_balance (xs : List Int) (units : ∀ z ∈ xs, z = 2 ∨ z = -2) :
    xs.sum.natAbs + 4 * min (xs.count 2) (xs.count (-2)) = 2 * xs.length := by
  obtain ⟨sz,net⟩ := signed_score_counts xs units
  omega

/-- Excess over the true signed surplus arises exactly from minority-sign
failures that neither one of the two global alignments can all cancel. -/
theorem best_excess_over_net (xs : List Int) (units : ∀ z ∈ xs, z = 2 ∨ z = -2) :
    bestAdjacent xs + 4 * max (pairedChanges xs) (pairedChanges xs.tail) =
      xs.sum.natAbs + 4 * min (xs.count 2) (xs.count (-2)) :=
  (best_cost_eq_length_sub_changes xs units).trans (abs_sum_balance xs units).symm

/-- Total failures counted line by line, paired with the maximum number of
cancellations one alignment per line can realize. -/
def lineTotals (L : List Cell) (t : List Event) : Nat × Nat :=
  let ps := completionOrder L t
  let keys := ((failedEvents L t).map axisKey).eraseDups
  ((keys.map (fun k => (lineScores k ps).length)).sum,
    (keys.map (fun k => let xs := lineScores k ps
                        max (pairedChanges xs) (pairedChanges xs.tail))).sum)

theorem best_traffic_balance (σ : SymbolField) (a n : Nat) (L : List Cell) :
    let t := trace σ a n
    bestAdjacentTraffic L t + 4*(lineTotals L t).2 = 2*(lineTotals L t).1 := by
  dsimp only [bestAdjacentTraffic,lineTotals]
  generalize ((failedEvents L (trace σ a n)).map axisKey).eraseDups = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := best_cost_eq_length_sub_changes _ (lineScores_units σ a n L k)
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Exact test for the proposed budget, in failed-pair units. -/
theorem best_budget_iff (σ : SymbolField) (a n : Nat) (L : List Cell) :
    let t := trace σ a n
    bestAdjacentTraffic L t ≤ 4*L.length ↔ (lineTotals L t).1 ≤ 2*L.length + 2*(lineTotals L t).2 := by
  have h := best_traffic_balance σ a n L
  dsimp only at h ⊢
  omega

private theorem trace_at (σ : SymbolField) (a n j : Nat) (e : Event)
    (h : (trace σ a n)[j]? = some e) :
    ((W σ (a+j)).cell, exitSide (W σ (a+j))) = e := by
  induction n generalizing a j with
  | zero => simp [trace] at h
  | succ n ih =>
    cases j with
    | zero => simpa [trace] using h
    | succ j =>
      simp only [trace,List.getElem?_cons_succ] at h
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using ih (a+1) j h

/-- Completion clocks are relative to the start of the full tested interval. -/
def InOneLap (σ : SymbolField) (hb : BlockAligned σ) (i a : Nat) (qs : List Failure) : Prop :=
  let T := returnTime σ hb.finiteRotorSupport i
  ∀ q ∈ qs, T ≤ a+q.clock ∧ a+q.clock < T+(stageLap σ hb.finiteRotorSupport i).length

private def tag (q : Failure) := (q.cell, decide (directionSign q.secondExit = 1))

private theorem lap_tags_nodup (σ : SymbolField) (hb : BlockAligned σ) (i a n : Nat)
    (L : List Cell) (qs : List Failure) (distinct : (qs.map Failure.clock).Nodup)
    (chosen : ∀ q ∈ qs, q ∈ completionOrder L (trace σ a n))
    (inLap : InOneLap σ hb i a qs) : (qs.map tag).Nodup := by
  let T := returnTime σ hb.finiteRotorSupport i
  let offset := fun q : Failure => a + q.clock - T
  have localTime (q : Failure) (hq : q ∈ qs) :
      T + offset q = a + q.clock ∧ offset q < (stageLap σ hb.finiteRotorSupport i).length := by
    have h := inLap q hq
    change T ≤ _ ∧ _ < T + _ at h
    dsimp only [offset]; omega
  have pos (q : Failure) (hq : q ∈ qs) :
      (W σ (T+offset q)).cell = q.cell ∧ exitSide (W σ (T+offset q)) = q.secondExit := by
    rw [(localTime q hq).1]
    exact Prod.mk.inj (trace_at σ a n q.clock _ (completion_departure _ _ q (chosen q hq)))
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp distinct).imp_of_mem
  intro q r hq hr ht eq
  have neq : offset q ≠ offset r := by
    have := (localTime q hq).1
    have := (localTime r hr).1
    change q.clock ≠ r.clock at ht
    omega
  obtain ⟨cell,sign⟩ := Prod.mk.inj (show tag q = tag r from eq)
  have opp := opposite_exits_in_lap σ hb i _ _ (localTime q hq).2 (localTime r hr).2 neq
    ((pos q hq).1.trans (cell.trans (pos r hr).1.symm))
  change exitSide (W σ (T+offset r)) = (exitSide (W σ (T+offset q))).opposite at opp
  rw [(pos r hr).2,(pos q hq).2] at opp
  rw [opp] at sign
  have rev (d : Side) : decide (directionSign d = 1) ≠ decide (directionSign d.opposite = 1) := by
    cases d <;> decide
  exact rev _ sign

/-- A canonical lap uses at most two completion slots per footprint cell,
even when the tested interval starts before the lap. -/
theorem lap_total_capacity (σ : SymbolField) (hb : BlockAligned σ) (i a n : Nat)
    (L : List Cell) (qs : List Failure) (distinct : (qs.map Failure.clock).Nodup)
    (chosen : ∀ q ∈ qs, q ∈ completionOrder L (trace σ a n))
    (inLap : InOneLap σ hb i a qs) : qs.length ≤ 2 * L.length := by
  let slots := fun sites : List Cell => sites.flatMap (fun c => [(c,false),(c,true)])
  have size (sites : List Cell) : (slots sites).length = 2 * sites.length := by
    induction sites with
    | nil => rfl
    | cons c cs ih => simp [slots] at ih ⊢; omega
  have sub : qs.map tag ⊆ slots L := by
    intro token ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    apply List.mem_flatMap.mpr
    refine ⟨q.cell,completion_site_mem _ _ q (chosen q hq),?_⟩
    simp [tag]; exact (Classical.em _).symm
  have nd := lap_tags_nodup σ hb i a n L qs distinct chosen inLap
  simpa only [List.length_map,size] using nd.length_le_of_subset sub

/-- At a fixed direction a canonical lap can use each cell on a line at most once. -/
theorem lap_capacity (σ : SymbolField) (hb : BlockAligned σ) (i a n : Nat)
    (L : List Cell) (d : Side) (k : LineKey) (qs : List Failure)
    (distinct : (qs.map Failure.clock).Nodup)
    (chosen : ∀ q ∈ qs, q ∈ completionOrder L (trace σ a n))
    (onLine : ∀ q ∈ qs, q.secondExit = d ∧ axisKey (q.cell,d) = k)
    (inLap : InOneLap σ hb i a qs) :
    qs.length ≤ (L.filter (fun c => axisKey (c,d) == k)).length := by
  have tags := lap_tags_nodup σ hb i a n L qs distinct chosen inLap
  have nd : (qs.map Failure.cell).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp tags).imp_of_mem
    intro q r hq hr ht eq
    apply ht
    simp only [tag,(onLine q hq).1,(onLine r hr).1,eq]
  have sub : qs.map Failure.cell ⊆ L.filter (fun c => axisKey (c,d) == k) := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    exact List.mem_filter.mpr ⟨completion_site_mem _ _ q (chosen q hq), beq_iff_eq.mpr (onLine q hq).2⟩
  simpa using nd.length_le_of_subset sub

end TurmiteLean.Parity.PairedDepartureBudget.VisitOrder
