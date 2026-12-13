import TurmiteLean.Parity.OverflowRepeats

/-! A positive outward count cannot start at an empty band. The number of
outward pairs must pay for the tolerance as well as every outward charge.
Each such pair uses two separate launches on this cut. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion

/-- Count reinforcing pairs in one specified sign, starting at an even phase. -/
def pairs (v : Int) : List Side → Nat
  | d :: e :: rest =>
      (if directionSign d = v ∧ directionSign e = v then 1 else 0) + pairs v rest
  | _ => 0

def aligned (v : Int) (s : Symbol) (xs : List Side) :=
  pairs v (if parity s = 0 then xs else xs.drop 1)

private theorem split_score (xs : List Side) :
    pairScore xs = (pairs 1 xs : Int) - pairs (-1) xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | d::e::xs =>
    rw [pairScore,split_score xs,pairs,pairs]
    cases d <;> cases e <;> simp [directionSign] <;> omega

private theorem pairs_snoc (v : Int) (xs : List Side) (d : Side) :
    pairs v xs ≤ pairs v (xs++[d]) ∧
      pairs v (xs++[d]) ≤ pairs v xs + if directionSign d = v then 1 else 0 := by
  match xs with
  | [] => simp [pairs]
  | [e] => simp [pairs]; split <;> split <;> omega
  | e::f::xs =>
    have := pairs_snoc v xs d
    simp only [List.cons_append,pairs] at *
    omega

private theorem aligned_snoc (v : Int) (s : Symbol) (xs : List Side) (d : Side) :
    aligned v s xs ≤ aligned v s (xs++[d]) ∧
      aligned v s (xs++[d]) ≤ aligned v s xs + if directionSign d = v then 1 else 0 := by
  unfold aligned
  split
  · exact pairs_snoc v xs d
  · cases xs with
    | nil => simp [pairs]
    | cons _ xs => simpa using pairs_snoc v xs d

private theorem twice_pairs (v : Int) (xs : List Side) :
    2*pairs v xs ≤ xs.countP (fun d => decide (directionSign d = v)) := by
  match xs with
  | [] => exact Nat.le_refl _
  | [_] => exact Nat.zero_le _
  | d::e::xs =>
    have := twice_pairs v xs
    by_cases h : directionSign d = v <;> by_cases g : directionSign e = v <;>
      simp [pairs,h,g] <;> omega

private theorem twice_aligned (v : Int) (s : Symbol) (xs : List Side) :
    2*aligned v s xs ≤ xs.countP (fun d => decide (directionSign d = v)) := by
  unfold aligned
  split
  · exact twice_pairs _ _
  · cases xs with
    | nil => exact Nat.le_refl _
    | cons d ds =>
      have := twice_pairs v ds
      rw [List.drop_succ_cons,List.drop_zero,List.countP_cons]
      omega

def tally (v : Int) (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  ((S.filter fun c => siteLine c == k).map fun c => aligned v (start c) (exits c t)).sum

theorem tally_score (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    completedLine start S k t = (tally 1 start S k t : Int) - tally (-1) start S k t := by
  unfold completedLine tally
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,completed,split_score]
    dsimp only [aligned]
    omega

private theorem tally_mono (v : Int) (start : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (e : Event) :
    tally v start S k p ≤ tally v start S k (p++[e]) := by
  unfold tally
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    obtain ⟨x,d⟩ := e
    by_cases eq : x = c
    · subst x
      rw [show exits c (p++[(c,d)]) = exits c p ++ [d] by simp [exits]]
      exact (aligned_snoc _ _ _ _).1
    · simp [exits,eq]


private theorem tally_step (v : Int) (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (k : LineKey) (p : List Event) (e : Event) :
    tally v start S k (p++[e]) ≤ tally v start S k p +
      if siteLine e.1 = k ∧ directionSign e.2 = v then 1 else 0 := by
  obtain ⟨x,d⟩ := e
  let A := S.filter fun c => siteLine c == k
  have help (cs : List Cell) (distinct : cs.Nodup) :
      (cs.map fun c => aligned v (start c) (exits c (p++[(x,d)]))).sum ≤
        (cs.map fun c => aligned v (start c) (exits c p)).sum +
          if x ∈ cs ∧ directionSign d = v then 1 else 0 := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have ⟨absent,ok⟩ := List.nodup_cons.mp distinct
      have rest := ih ok
      simp only [List.map_cons,List.sum_cons]
      by_cases eq : x = c
      · subst x
        have h := (aligned_snoc v (start c) (exits c p) d).2
        rw [show exits c (p++[(c,d)]) = exits c p ++ [d] by simp [exits]]
        simp only [absent,false_and,ite_false,List.mem_cons,true_or,true_and] at rest ⊢
        omega
      · rw [show exits c (p++[(x,d)]) = exits c p by simp [exits,eq]]
        simp only [List.mem_cons,eq,false_or]
        omega
  have h := help A (nd.filter _)
  simp only [tally,A,List.mem_filter,beq_iff_eq] at h ⊢
  by_cases a : x ∈ S <;> simp [a] at h ⊢ <;> omega

/-- Each counter is bounded by the number of reinforcing pairs of that
sign after deducting the initial tolerance. Simultaneous induction is
essential when the line has already overflowed in the other direction. -/
theorem counters_le_pairs (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :
    let x := book start S k t
    let b := tolerance S k
    x.pos ≤ tally 1 start S k t - b ∧ x.neg ≤ tally (-1) start S k t - b := by
  rw [← List.reverse_reverse t]
  generalize t.reverse = ys
  induction ys with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons e xs ih =>
    rw [List.reverse_cons]
    have pos := tally_mono 1 start S k xs.reverse e
    have neg := tally_mono (-1) start S k xs.reverse e
    rw [book_snoc,tally_score]
    dsimp only [Ledger.shift] at *
    omega

/-- Count physical outward departures from the line. -/
def launch (k : LineKey) (e : Event) : Bool :=
  decide (axisKey e = k ∧ orient k (directionSign e.2) = -1)

def outsideSign (k : LineKey) : Int := if toward k then -1 else 1

private theorem selected (k : LineKey) (e : Event) :
    launch k e = true ↔ axisKey e = k ∧ directionSign e.2 = outsideSign k := by
  cases pol : toward k <;> simp [launch,orient,outsideSign,pol] <;> omega

private theorem count_snoc (k : LineKey) (S : List Cell) (nd : S.Nodup) (start : SymbolField)
    (p : List Event) (e : Event) (phys : siteLine e.1 = axisKey e) :
    let x := book start S k p
    let y := book start S k (p++[e])
    outward k y ≤ outward k x + if launch k e then 1 else 0 := by
  have lo := book_fits start S k p
  have one := tally_score start S k p
  have two := tally_score start S k (p++[e])
  have a := tally_mono 1 start S k p e
  have b := tally_mono (-1) start S k p e
  have c := tally_step 1 start S nd k p e
  have d := tally_step (-1) start S nd k p e
  rw [phys] at c d
  rw [book_snoc]
  unfold Ledger.fits at lo
  cases pol : toward k <;>
    simp only [outward,pol,Ledger.shift,selected,outsideSign,Bool.false_eq_true,ite_true,ite_false] at * <;>
    omega


private theorem count_by_site (k : LineKey) (S : List Cell) (nd : S.Nodup)
    (t : List Event) (sub : ∀ e ∈ t, e.1 ∈ S) (phys : ∀ e ∈ t, siteLine e.1 = axisKey e) :
    t.countP (launch k) =
      ((S.filter fun c => siteLine c == k).map fun c =>
        (exits c t).countP (fun d => decide (directionSign d = outsideSign k))).sum := by
  let f := fun (c : Cell) (d : Side) =>
    if siteLine c = k ∧ directionSign d = outsideSign k then (1 : Int) else 0
  have raw : (t.map fun e => f e.1 e.2).sum = (t.countP (launch k) : Int) := by
    clear sub
    induction t with
    | nil => rfl
    | cons e t ih =>
      have key := phys e (by simp)
      rw [List.map_cons,List.sum_cons,ih (fun _ h => phys _ (List.mem_cons_of_mem _ h))]
      simp only [f,key,List.countP_cons,selected]
      split <;> omega
  have localSum (c : Cell) (xs : List Side) :
      (xs.map (f c)).sum = if siteLine c = k then
        ((xs.countP (fun d => decide (directionSign d = outsideSign k))) : Int) else 0 := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      by_cases eq : siteLine c = k <;> by_cases same : directionSign d = outsideSign k <;>
        simp [f,eq,same] <;> omega
  rw [sum_by_site f S t nd sub] at raw
  have sum (cs : List Cell) : (cs.map fun c => ((exits c t).map (f c)).sum).sum =
      (((cs.filter fun c => siteLine c == k).map fun c =>
        (exits c t).countP (fun d => decide (directionSign d = outsideSign k))).sum : Int) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons,ih,localSum]
      by_cases eq : siteLine c = k <;> simp [eq]
  exact Int.ofNat_inj.mp (raw.symm.trans (sum S))

/-- If this line overflows outwards, every unit of its initial band
also needs an outward reinforcing pair. No charge for inactive lines. -/
theorem launch_capacity (σ : SymbolField) (a n : Nat) (k : LineKey)
    (S : List Cell) (nd : S.Nodup) (sub : ∀ e ∈ trace σ a n, e.1 ∈ S) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let o := outward k (book start S k t)
    0 < o → 2*(tolerance S k + o) ≤ t.countP (launch k) := by
  intro t start o positive
  have pairsEnough : tolerance S k + o ≤ tally (outsideSign k) start S k t := by
    have h := counters_le_pairs start S k t
    cases pol : toward k <;> simp [outsideSign,o,outward,pol] at positive ⊢ <;> omega
  apply Nat.le_trans (Nat.mul_le_mul_left 2 pairsEnough)
  rw [count_by_site k S nd t sub (physical_key σ a n)]
  unfold tally
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h := twice_aligned (outsideSign k) (start c) (exits c t)
    simp only [List.map_cons,List.sum_cons]
    omega

/-- One outward charge has a well-defined physical time, line and sign. -/
def charged (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) (e : Event) :=
  decide (outward k (book start S k p) < outward k (book start S k (p++[e])))

theorem charge_launch (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p : List Event) (e : Event) (phys : siteLine e.1 = axisKey e)
    (hit : charged start S k p e = true) : launch k e = true := by
  have h := count_snoc k S nd start p e phys
  simp [charged] at hit
  split at h <;> first | assumption | omega


/-- One list entry per charged departure, in time order. Sites may recur. -/
def marks (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) :
    List Event → List Event
  | [] => []
  | e::es =>
    let rest := marks start S k (p++[e]) es
    if charged start S k p e then e::rest else rest

private theorem marks_count (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (k : LineKey) (p t : List Event) (phys : ∀ e ∈ t, siteLine e.1 = axisKey e) :
    (marks start S k p t).length + outward k (book start S k p) =
      outward k (book start S k (p++t)) := by
  induction t generalizing p with
  | nil => simp [marks]
  | cons e es ih =>
    have h := ih (p++[e]) (fun x hx => phys x (List.mem_cons_of_mem _ hx))
    rw [List.append_assoc,List.singleton_append] at h
    have lo := (line_mono start S k p [e]).2
    have step := count_snoc k S nd start p e (phys _ (by simp))
    simp only [marks,charged,decide_eq_true_eq]
    split
    · rw [List.length_cons]; split at step <;> omega
    · omega

def chargedEvents (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  ks.flatMap fun k => marks start S k [] t

theorem events_count (σ : SymbolField) (a n : Nat) (S : List Cell) (nd : S.Nodup)
    (ks : List LineKey) :
    let start := (W σ a).symbols
    let t := trace σ a n
    (chargedEvents start S ks t).length = outside start S ks t := by
  intro start t
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := marks_count start S nd k [] t (physical_key σ a n)
    have init : outward k (book start S k []) = 0 := by simp [book,outward,scan]
    rw [init,Nat.add_zero,List.nil_append] at h
    simp only [chargedEvents,List.flatMap_cons,List.length_append,outside,List.map_cons,List.sum_cons] at ih ⊢
    rw [h,ih]

private theorem no_charge (σ : SymbolField) (a n : Nat) (k : LineKey) (S : List Cell)
    (nd : (trace σ a n).Nodup) :
    book (W σ a).symbols S k (trace σ a n) = ⟨0,0⟩ := by
  induction n with
  | zero => simp [trace,book,scan]
  | succ n ih =>
    have app : trace σ a (n+1) =
        trace σ a n ++ [((W σ (a+n)).cell,exitSide (W σ (a+n)))] := by
      rw [trace_append]; simp [trace]
    rw [app,List.nodup_append] at nd
    have same : book (W σ a).symbols S k (trace σ a (n+1)) =
        book (W σ a).symbols S k (trace σ a n) := by
      apply Classical.byContradiction
      intro change
      exact nd.2.2 _ (prior_edge σ a n _ S k change) _ (List.mem_singleton_self _) rfl
    exact same.trans (ih nd.1)

/-- If no north-facing return occurs, the interval is a single lap
piece and no directed departure can repeat. This includes short gaps. -/
theorem no_return (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (S : List Cell) (ks : List LineKey)
    (none : (exits gate (trace σ a n)).count .north = 0) :
    outside (W σ a).symbols S ks (trace σ a n) = 0 := by
  let i := lapIndex σ hb a
  let T := returnTime σ hb.finiteRotorSupport
  have same : lapIndex σ hb (a+n) = i := by
    have h := returns_count σ hb a n
    unfold i
    omega
  have lo : T i ≤ a := (clock_in_lap σ hb a).choose_spec.1
  have hi : a+n < T (lapIndex σ hb (a+n)+1) := (clock_in_lap σ hb (a+n)).choose_spec.2
  rw [same] at hi
  have eq : T (i+1) = T i + (stageLap σ hb.finiteRotorSupport i).length := returnTime_succ _ _ _
  have piece : LapPiece σ hb (trace σ a n) := by
    refine ⟨i,a-T i,n,by omega,?_⟩
    change trace σ a n = trace σ (T i + (a-T i)) n
    rw [Nat.add_sub_of_le lo]
  have nd := lap_piece_nodup σ hb _ piece
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := no_charge σ a n k S nd
    simp [outside,h,outward] at ih ⊢
    exact ih

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion
