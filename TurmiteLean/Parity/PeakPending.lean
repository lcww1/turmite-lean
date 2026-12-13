import TurmiteLean.Parity.PeakBound

/-! Which cells can contribute a positive completion in one lap?
Only an outward half-pair pending at the cut can do so, and its next
exit must be outward too. Count each such site once. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak

open Excursion

/-- The last unpaired sign, after skipping any opening orphan. -/
def leftover : List Side → Option Int
  | [] => none
  | [d] => some (directionSign d)
  | _::_::ds => leftover ds

def pending (s : Symbol) (xs : List Side) :=
  leftover (if parity s = 0 then xs else xs.drop 1)

private theorem distinct_signs (c : Cell) (t : List Event) (nd : t.Nodup)
    (phys : ∀ e ∈ t, siteLine e.1 = axisKey e) :
    ((exits c t).map directionSign).Nodup := by
  induction t with
  | nil => simp [exits]
  | cons e t ih =>
    obtain ⟨x,d⟩ := e
    have ⟨notin,ok⟩ := List.nodup_cons.mp nd
    have tail := ih ok (fun e h => phys _ (List.mem_cons_of_mem _ h))
    by_cases same : x = c
    · subst x
      rw [show exits c ((c,d)::t) = d::exits c t by simp [exits],List.map_cons,List.nodup_cons]
      refine ⟨?_,tail⟩
      intro h
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp h
      obtain ⟨⟨z,r⟩,seen,val⟩ := List.mem_filterMap.mp mem
      simp at val
      obtain ⟨rfl,rfl⟩ := val
      have key : axisKey (z,r) = axisKey (z,d) :=
        (phys (z,r) (List.mem_cons_of_mem (z,d) seen)).symm.trans (phys (z,d) (by simp))
      have dir : r = d := by cases r <;> cases d <;> simp_all [directionSign,axisKey]
      exact notin (dir ▸ seen)
    · simpa [exits,same] using tail

private theorem no_pair (v : Int) (xs : List Side) (nd : (xs.map directionSign).Nodup) :
    pairs v xs = 0 := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a::b::xs =>
    have h := List.nodup_cons.mp nd
    have ne : directionSign a ≠ directionSign b := fun eq =>
      h.1 (List.mem_cons.mpr (.inl eq))
    rw [pairs,no_pair v xs (List.nodup_cons.mp h.2).2]
    split <;> first | rfl | omega

def meets (v : Int) (op : Option Int) (ys : List Side) : Nat :=
  if op = some v ∧ ys.head?.map directionSign = some v then 1 else 0

private theorem pair_join (v : Int) (xs ys : List Side) (nd : (ys.map directionSign).Nodup) :
    pairs v (xs++ys) = pairs v xs + meets v (leftover xs) ys := by
  match xs with
  | [] => simp [no_pair v ys nd,pairs,meets,leftover]
  | [d] =>
    cases ys with
    | nil => simp [pairs,meets,leftover]
    | cons e ys =>
      have zero := no_pair v ys (List.nodup_cons.mp nd).2
      simp [pairs,meets,leftover,zero]
  | d::e::xs =>
    simp only [List.cons_append,pairs,leftover,pair_join v xs ys nd,Nat.add_assoc]

theorem first_exit (v : Int) (s : Symbol) (xs ys : List Side) (nd : (ys.map directionSign).Nodup) :
    aligned v s (xs++ys) = aligned v s xs + meets v (pending s xs) ys := by
  unfold aligned pending
  split
  · exact pair_join v xs ys nd
  · cases xs with
    | cons d xs => simpa using pair_join v xs ys nd
    | nil =>
      cases ys with
      | nil => rfl
      | cons e ys =>
        have zero := no_pair v ys (List.nodup_cons.mp nd).2
        simp [pairs,leftover,meets,zero]


private theorem one_change (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p : List Event) (e : Event) :
    let f := score start S k
    let A := tally (outsideSign k) start S k
    A (p++[e]) = A p + if f p < f (p++[e]) then 1 else 0 := by
  have a := tally_mono 1 start S k p e
  have b := tally_mono (-1) start S k p e
  have x := tally_step 1 start S nd k p e
  have y := tally_step (-1) start S nd k p e
  cases pol : toward k <;> simp [score,tally_score,orient,outsideSign,pol] <;>
    split at x <;> split at y <;> split <;> omega

theorem count_positive (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p b : List Event) :
    let A := tally (outsideSign k) start S k
    A (p++b) = A p + (signs (score start S k) p b).count true := by
  intro A
  induction b generalizing p with
  | nil => simp [signs]
  | cons e b ih =>
    have h := ih (p++[e])
    rw [List.append_assoc,List.singleton_append] at h
    rw [h,signs]
    have step := one_change start S nd k p e
    unfold A
    by_cases eq : score start S k (p++[e]) = score start S k p
    · simp [eq] at step ⊢
      omega
    by_cases inc : score start S k p < score start S k (p++[e]) <;>
      simp [eq,inc] at step ⊢ <;> omega

def opportunities (start : SymbolField) (S : List Cell) (k : LineKey) (p b : List Event) :=
  ((S.filter fun c => siteLine c == k).map fun c =>
    meets (outsideSign k) (pending (start c) (exits c p)) (exits c b)).sum

/-- Exact count, using only the pending signs at entry and the
first exit at each site of this lap piece. -/
theorem lap_first_exits (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (nd : S.Nodup) (k : LineKey) (p b : List Event) (piece : LapPiece σ hb b) :
    credit 0 (signs (score start S k) p b) = opportunities start S k p b := by
  have ok := lap_piece_nodup σ hb b piece
  obtain ⟨i,j,n,_,eq⟩ := piece
  have phys : ∀ e ∈ b, siteLine e.1 = axisKey e := by rw [eq]; exact physical_key σ _ _
  have add : tally (outsideSign k) start S k (p++b) =
      tally (outsideSign k) start S k p + opportunities start S k p b := by
    unfold tally opportunities
    induction S.filter (fun c => siteLine c == k) with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [show exits c (p++b) = exits c p ++ exits c b by simp [exits],
        first_exit _ _ _ _ (distinct_signs c b ok phys),ih]
      omega
  rw [count_positive start S nd] at add
  exact Nat.add_left_cancel add


/-- The number of sites already carrying an outward half-pair,
without even looking at the next lap. -/
def inventory (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) :=
  ((S.filter fun c => siteLine c == k).filter fun c =>
    decide (pending (start c) (exits c p) = some (outsideSign k))).length

theorem opportunity_cap (start : SymbolField) (S : List Cell) (k : LineKey) (p b : List Event) :
    opportunities start S k p b ≤ inventory start S k p := by
  unfold opportunities inventory
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    by_cases h : pending (start c) (exits c p) = some (outsideSign k)
    · simp [meets,h] at ih ⊢
      split <;> omega
    · simpa [meets,h] using ih

/-- A line cannot make a new outward record above tolerance in this
piece if the deficit at entry already covers its pending outward sites. -/
theorem lap_ceiling (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (nd : S.Nodup) (k : LineKey) (p b : List Event) (piece : LapPiece σ hb b) :
    let f := score start S k
    let w := signs f p b
    (extrema f p b).2 ≤ f p + (continuations true w : Int) ∧
    continuations true w ≤ opportunities start S k p b ∧
    opportunities start S k p b ≤ inventory start S k p := by
  intro f w
  have gain := rise_le 1 w
  have step := credit_step 0 w
  have count : credit 0 w = _ := lap_first_exits σ hb start S nd k p b piece
  rw [one_round] at gain
  rw [one_round,count] at step
  refine ⟨?_,step,opportunity_cap _ _ _ _ _⟩
  have eq : (extrema f p b).2 = f p + rise w := (signs_spec start S nd k p b).2
  omega

/-- At a physical cut this bound can be evaluated from the traffic
difference between neighbouring cuts, the endpoint transport and
the unmatched signs, all at the opening of the piece. -/
theorem cut_certificate (σ : SymbolField) (hb : BlockAligned σ)
    (a j : Nat) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (b : List Event) (piece : LapPiece σ hb b) (u : Nat) :
    let start := (W σ a).symbols
    let p := trace σ a j
    let f := score start S k
    (-orient k (gradient k p + endpoint k (W σ a).cell (W σ (a+j)).cell)) +
      residualSign start S k p + 2*(inventory start S k p : Int) ≤
        2*((tolerance S k : Int) + u) →
    ((extrema f p b).2 - tolerance S k).toNat ≤ u := by
  intro start p f cap
  obtain ⟨hi,step,fin⟩ := lap_ceiling σ hb start S nd k p b piece
  have rawEq := raw_tail start S k p
  rw [raw,show net k p = _ from trace_net σ a j k] at rawEq
  unfold f
  unfold p at *
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak
