import TurmiteLean.Parity.ReflectedTraffic

/-! Bound a signed prefix range by keeping at most b units of bias of
either sign. Count only the positive and negative excess. The greedy
rule minimises both counts simultaneously. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin

structure Ledger where
  pos : Nat
  neg : Nat

def Ledger.fits (x : Ledger) (b : Nat) (z : Int) :=
  -(b : Int) ≤ z - x.pos + x.neg ∧ z - x.pos + x.neg ≤ b

/-- Move the centre only as far as necessary to keep z inside the band.
The two counters never decrease. -/
def Ledger.shift (x : Ledger) (b : Nat) (z : Int) : Ledger :=
  ⟨max x.pos (z + x.neg - b).toNat, max x.neg ((x.pos : Int) - z - b).toNat⟩

theorem Ledger.shift_spec (x : Ledger) (b : Nat) (z : Int) :
    x.pos ≤ (x.shift b z).pos ∧ x.neg ≤ (x.shift b z).neg ∧ (x.shift b z).fits b z := by
  dsimp only [Ledger.shift,Ledger.fits]
  omega

def scan (b : Nat) (f : List Event → Int) (pre : List Event) :
    List Event → Ledger → Ledger
  | [], x => x
  | e :: es, x =>
    let p := pre ++ [e]
    scan b f p es (x.shift b (f p))

/-- An alternative choice of nondecreasing counters for the same prefixes.
The step chooses a new pair of counts before every successive sample. -/
inductive Covers (b : Nat) (f : List Event → Int) :
    List Event → List Event → Ledger → Ledger → Prop where
  | done (pre x) : Covers b f pre [] x x
  | step {pre e es x y z} : x.pos ≤ y.pos → x.neg ≤ y.neg →
      y.fits b (f (pre++[e])) → Covers b f (pre++[e]) es y z →
      Covers b f pre (e::es) x z

theorem scan_covers (b : Nat) (f : List Event → Int) (pre t : List Event) (x : Ledger) :
    Covers b f pre t x (scan b f pre t x) := by
  induction t generalizing pre x with
  | nil => exact .done _ _
  | cons e es ih =>
    obtain ⟨p,n,h⟩ := x.shift_spec b (f (pre++[e]))
    exact .step p n h (ih _ _)

/-- No other admissible sequence can finish with fewer positive charges
or fewer negative charges, even if it knows the future. -/
theorem scan_minimal {b : Nat} {f : List Event → Int} {pre t : List Event} {y z : Ledger}
    (cover : Covers b f pre t y z) (x : Ledger) (p : x.pos ≤ y.pos) (n : x.neg ≤ y.neg) :
    (scan b f pre t x).pos ≤ z.pos ∧ (scan b f pre t x).neg ≤ z.neg := by
  induction cover generalizing x with
  | done => exact ⟨p,n⟩
  | step hp hn h _ ih =>
    rw [scan]
    unfold Ledger.fits at h
    apply ih <;> dsimp only [Ledger.shift] <;> omega

/-- To compare a low and high, only one direction is charged between
them. This also works when the high occurs first. -/
private theorem cover_extrema {b : Nat} {f : List Event → Int} {pre t : List Event} {x y : Ledger}
    (cover : Covers b f pre t x y) (valid : x.fits b (f pre)) :
    let w := extrema f pre t
    x.pos ≤ y.pos ∧ x.neg ≤ y.neg ∧
    (x.pos : Int) - y.neg - b ≤ w.1 ∧ w.2 ≤ (y.pos : Int) - x.neg + b ∧
    w.2 - w.1 ≤ max ((y.pos : Int) - x.pos) ((y.neg : Int) - x.neg) + 2*b := by
  induction cover with
  | done =>
    dsimp only [extrema,Ledger.fits] at *
    omega
  | step hp hn h _ ih =>
    have tail := ih h
    dsimp only [extrema,Ledger.fits] at valid tail ⊢
    omega

def overflow (b : Nat) (start : SymbolField) (S : List Cell) (k : LineKey)
    (t : List Event) : Nat :=
  let final := scan b (completedLine start S k) [] t ⟨0,0⟩
  max final.pos final.neg

theorem width_le_overflow (b : Nat) (start : SymbolField) (S : List Cell) (k : LineKey)
    (t : List Event) :
    completionWidth start S k t ≤ overflow b start S k t + 2*b := by
  let f := completedLine start S k
  have zero : f [] = 0 := by
    unfold f completedLine
    induction S with
    | nil => rfl
    | cons c cs ih =>
      have empty : completed (start c) (exits c []) = 0 := by
        unfold completed; split <;> rfl
      by_cases eq : siteLine c = k <;> simp [eq,empty,ih]
  have initial : Ledger.fits ⟨0,0⟩ b (f []) := by simp [Ledger.fits,zero]
  have h := cover_extrema (scan_covers b f [] t _ ) initial
  obtain ⟨_,_,lo,hi,span⟩ := h
  have emin := prefix_extrema_bounds f [] [] t
  simp only [List.nil_append] at emin
  dsimp only [f,completionWidth,overflow] at lo hi span emin ⊢
  omega


/-- Give each line one unit of tolerance for every eight sites it uses.
The line bound itself works at every nonnegative tolerance. -/
def tolerance (S : List Cell) (k : LineKey) := capacity S k / 8

def space (S : List Cell) (ks : List LineKey) := (ks.map (tolerance S)).sum

def spill (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => overflow (tolerance S k) start S k t).sum

theorem aggregate (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :
    completionRange start S ks t ≤ spill start S ks t + 2*space S ks := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    have one := width_le_overflow (tolerance S k) start S k t
    simp only [completionRange,spill,space,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- The sites of the return row are excluded from the space charge. -/
theorem space_bound (S : List Cell) (ks : List LineKey) (keys : ks.Nodup) :
    8*space S (otherLines ks) + capacity S row ≤ S.length := by
  have aux (K : List LineKey) : 8*space S K ≤ (K.map (capacity S)).sum := by
    induction K with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      simp only [space,List.map_cons,List.sum_cons,tolerance] at ih ⊢
      omega
  have nd : (row :: otherLines ks).Nodup :=
    List.nodup_cons.mpr ⟨by simp [otherLines],keys.filter _⟩
  have cap := capacity_total S _ nd
  simp only [List.map_cons,List.sum_cons] at cap
  have := aux (otherLines ks)
  omega

/-- A bound using odd-lap mirror contacts for the return row and the
excess of signed bias outside a fixed band everywhere else. No estimate
on the distribution of contacts or signs is assumed. -/
theorem reflected_bound (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n))
    (S : List Cell) (nd : S.Nodup) (ks : List LineKey) (keys : ks.Nodup) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let xs := traffic S (gapLaps σ hb a n)
    let r := lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1)
    let d := (exits gate t).count .south
    completionRange start S ks t ≤
      max (gateBudget r d) (xs.sum - orphans start S t) +
      spill start S (otherLines ks) t + 2*space S (otherLines ks) := by
  intro t start xs r d
  have rowBound := row_width_le_returns σ hb hr (a+1) n S nd
  have debt := reflected_debt σ hb hr a n first last S nd
  have split := take_row start S ks t keys
  have other := aggregate start S (otherLines ks) t
  dsimp only [start,t,xs,r,d] at *
  omega

/-- Count empty laps and visits after the first. The resulting test
does not require computing either extremum of any line. -/
theorem area_of_overflow (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (away : (W σ a).cell ≠ gate)
    (L : List Cell) (inside : ∀ j < n, (W σ (a+1+j)).cell ∈ L) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let S := (t.map Prod.fst).eraseDups
    let xs := traffic S (gapLaps σ hb a n)
    let r := lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1)
    let d := (exits gate t).count .south
    let ks := otherLines (footprintLines L)
    extra xs + d/2 ≤ emptyLaps xs + orphans start S t →
    gateBudget r d + spill start S ks t + 2*space S ks ≤ 2*(L.length-S.length) →
    completionRange start S (footprintLines L) t ≤ 2*(L.length-S.length) ∧
    S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length := by
  intro t start S xs r d ks settle budget
  have nd : S.Nodup := distinct_keys _
  have charge := (debt_iff_discount σ hb hr a n first last away S nd).mpr settle
  have debt := reflected_debt σ hb hr a n first last S nd
  have all := reflected_bound σ hb hr a n first last S nd (footprintLines L) (distinct_keys _)
  have bound : completionRange start S (footprintLines L) t ≤ 2*(L.length-S.length) := by
    dsimp only [start,t,xs,r,d,ks] at all charge debt budget ⊢
    omega
  exact ⟨bound,area_budget_of_completions σ (a+1) n L inside bound⟩

/-- A coarser target with two copies of the untouched area. One funds
the gate and the overflows, the other pays for the line tolerances. -/
theorem area_of_two_budgets (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (away : (W σ a).cell ≠ gate)
    (L : List Cell) (inside : ∀ j < n, (W σ (a+1+j)).cell ∈ L) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let S := (t.map Prod.fst).eraseDups
    let xs := traffic S (gapLaps σ hb a n)
    let r := lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1)
    let d := (exits gate t).count .south
    let ks := otherLines (footprintLines L)
    let u := L.length-S.length
    extra xs + d/2 ≤ emptyLaps xs →
    S.length ≤ 4*u →
    gateBudget r d + spill start S ks t ≤ u →
    completionRange start S (footprintLines L) t ≤ 2*u ∧
    S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length := by
  intro t start S xs r d ks u contacts small limit
  have h : 8*space S ks + capacity S row ≤ S.length :=
    space_bound S (footprintLines L) (distinct_keys _)
  have budget : gateBudget r d + spill start S ks t + 2*space S ks ≤ 2*u := by omega
  exact area_of_overflow σ hb hr a n first last away L inside
    (Nat.le_trans contacts (Nat.le_add_right _ _)) budget

/-- The traffic test is needed only for long gaps. Use the upper visits
directly, so even there no gate dominance or orphan estimate is required.
The signed-pair bound holds with fresh quartet slots on every slice. -/
theorem signed_pairs_of_duration_or_traffic (σ : SymbolField) (hb : BlockAligned σ)
    (hr : ReflInvariant σ) (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n))
    (L : List Cell) (nd : L.Nodup) (inside : ∀ j < n, (W σ (a+1+j)).cell ∈ L) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let S := (t.map Prod.fst).eraseDups
    let xs := traffic S (gapLaps σ hb a n)
    let r := lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1)
    let d := (exits gate t).count .south
    let ks := otherLines (footprintLines L)
    (2*L.length+1 < n → max (gateBudget r d) xs.sum +
      spill start S ks t + 2*space S ks ≤ 2*(L.length-S.length)) →
    S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length ∧
    ∀ pre mid post, pre+mid+post = n →
      signedPairs L (trace σ (a+1+pre) mid) ≤ 2*L.length := by
  intro t start S xs r d ks test
  have len : t.length = n := trace_length _ _ _
  have distinct : S.Nodup := distinct_keys _
  have range : S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length := by
    by_cases short : n ≤ 2*L.length+1
    · have sub : S ⊆ L := by
        intro c hc
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
        obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp he
        have eq := VisitOrder.trace_at σ (a+1) n j _ ((List.getElem?_eq_getElem hj).trans (congrArg some h))
        rw [← eq]
        exact inside j (by omega)
      exact area_budget_short _ (distinct_keys _) t _ _ (List.Nodup.length_le_of_subset distinct sub)
        (by omega)
    · have h := reflected_bound σ hb hr a n first last S distinct (footprintLines L) (distinct_keys _)
      have enough := test (by omega)
      apply area_budget_of_completions σ (a+1) n L inside
      dsimp only [start,S,t,xs,r,d,ks] at h enough
      omega
  refine ⟨range,?_⟩
  intro pre mid post eq
  have sub (j : Nat) (hj : j < mid) : (W σ (a+1+pre+j)).cell ∈ S := by
    have atj := VisitOrder.trace_at σ (a+1) n (pre+j) _
      (List.getElem?_eq_getElem (show pre+j < t.length by omega))
    apply List.mem_eraseDups.mpr
    refine List.mem_map.mpr ⟨_,List.getElem_mem (show pre+j < t.length by omega),?_⟩
    rw [← atj,Nat.add_assoc (a+1)]
  have stay (j : Nat) (hj : j < mid) : (W σ (a+1+pre+j)).cell ∈ L := by
    rw [Nat.add_assoc (a+1)]
    exact inside (pre+j) (by omega)
  have bound := signed_pairs_le_sites_add_half_range σ (a+1) pre mid post L S nd stay sub
  rw [eq] at bound
  exact Nat.le_trans bound range

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin
