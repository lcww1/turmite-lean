import TurmiteLean.Parity.LineOverflow

/-! Orient each non-return line towards (0,-1), with east positive at x=0.
The signed sum telescopes. Only two central counts survive, irrespective
of the length or shape of the path. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance

def toward : LineKey → Bool
  | (.horizontal,x) => decide (x ≤ 0)
  | (.vertical,y) => decide (y < -1)

def orient (k : LineKey) (z : Int) : Int := if toward k then z else -z

def radius (c : Cell) : Int := c.1.natAbs + ((c.2+1).natAbs : Int)

def eastZero (t : List Event) := t.countP (fun e => e.1.1 == 0 && e.2 == .east)
def rowReads (t : List Event) := t.countP (fun e => axisKey e == row)
def centralCount (t : List Event) := 2*eastZero t + rowReads t

def signedNet (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => orient k (net k t)).sum

private theorem signed_cons (ks : List LineKey) (nd : ks.Nodup) (e : Event) (t : List Event) :
    signedNet ks (e::t) = (if axisKey e ∈ ks then orient (axisKey e) (directionSign e.2) else 0)
      + signedNet ks t := by
  have point (k : LineKey) : orient k (net k (e::t)) =
      if axisKey e = k then orient (axisKey e) (directionSign e.2) + orient k (net k t)
      else orient k (net k t) := by
    by_cases eq : axisKey e = k
    · subst k
      simp [net,orient]
      split <;> omega
    · simp [net,eq]
  unfold signedNet
  simp only [point]
  have charge := split_charge ks (fun k => orient k (net k t)) (axisKey e)
    (orient (axisKey e) (directionSign e.2)) nd
  by_cases h : axisKey e ∈ ks <;> simp only [h,ite_true,ite_false] at charge ⊢ <;> exact charge

private theorem step (c : Cell) (d : Side) :
    (if axisKey (c,d) = row then 0 else orient (axisKey (c,d)) (directionSign d)) =
      radius c - radius (neighbour c d) + centralCount [(c,d)] := by
  obtain ⟨x,y⟩ := c
  cases d <;> simp [radius,neighbour,axisKey,directionSign,orient,toward,centralCount,eastZero,
    rowReads,row,List.countP_cons] <;> (repeat' split) <;> omega

theorem line_mem (L : List Cell) (e : Event) (inL : e.1 ∈ L) :
    axisKey e ∈ footprintLines L := by
  obtain ⟨c,d⟩ := e
  apply List.mem_eraseDups.mpr
  cases d <;> simp only [axisKey,List.mem_append] <;>
    first | exact Or.inl (List.mem_map.mpr ⟨c,inL,rfl⟩) | exact Or.inr (List.mem_map.mpr ⟨c,inL,rfl⟩)

/-- A physical identity for every interval, with no lap or endpoint assumptions. -/
theorem distance_net (σ : SymbolField) (a n : Nat) (L : List Cell)
    (inside : ∀ e ∈ trace σ a n, e.1 ∈ L) :
    signedNet (otherLines (footprintLines L)) (trace σ a n) =
      radius (W σ a).cell - radius (W σ (a+n)).cell + centralCount (trace σ a n) := by
  induction n generalizing a with
  | zero => simp [signedNet,trace,net,orient,centralCount,eastZero,rowReads,List.map_const',
      List.sum_replicate_int]
  | succ n ih =>
    let c := (W σ a).cell
    let d := exitSide (W σ a)
    let t := trace σ (a+1) n
    rw [trace] at inside ⊢
    have h := ih (a+1) (fun e he => inside e (List.mem_cons_of_mem _ he))
    have mem : axisKey (c,d) ∈ footprintLines L := line_mem L (c,d) (inside _ (by simp [c,d]))
    have filt : axisKey (c,d) ∈ otherLines (footprintLines L) ↔ axisKey (c,d) ≠ row := by
      simp [otherLines,mem]
    have nd : (otherLines (footprintLines L)).Nodup :=
      (show (footprintLines L).Nodup from distinct_keys _).filter _
    have add : centralCount ((c,d)::t) = centralCount [(c,d)] + centralCount t := by
      simp [centralCount,eastZero,rowReads,List.countP_cons]
      omega
    have move : (W σ (a+1)).cell = neighbour c d := rfl
    rw [move] at h
    rw [show a+(n+1) = a+1+n by omega,signed_cons _ nd]
    change (if axisKey (c,d) ∈ otherLines (footprintLines L) then orient (axisKey (c,d))
        (directionSign d) else 0) + signedNet _ t =
      radius c - radius (W σ (a+1+n)).cell + centralCount ((c,d)::t)
    simp only [filt,ne_eq,ite_not,step,add]
    dsimp only [t] at *
    omega


/-- The charged direction on a line is the larger counter. Orientation
distinguishes the part flowing towards the centre from the exception. -/
def book (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  scan (tolerance S k) (completedLine start S k) [] t ⟨0,0⟩

def inward (k : LineKey) (x : Ledger) := if toward k then x.pos else x.neg
def outward (k : LineKey) (x : Ledger) := if toward k then x.neg else x.pos

def residualSign (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  orient k (net k t - 2*completedLine start S k t)

def balance (start : SymbolField) (S : List Cell) (k : LineKey) (t : List Event) :=
  let x := book start S k t
  orient k (completedLine start S k t - x.pos + x.neg)

def outside (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => outward k (book start S k t)).sum

def insideCount (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => inward k (book start S k t)).sum

def excess (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k =>
    let x := book start S k t
    outward k x - inward k x).sum

def tailSum (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => residualSign start S k t).sum

def held (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => balance start S k t).sum

/-- The sign of the larger count matters only on lines with net outward overflow. -/
theorem directional_split (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (t : List Event) :
    spill start S ks t = insideCount start S ks t + excess start S ks t ∧
      excess start S ks t ≤ outside start S ks t := by
  induction ks with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons k ks ih =>
    have eq : overflow (tolerance S k) start S k t =
        max (inward k (book start S k t)) (outward k (book start S k t)) := by
      simp only [overflow,inward,outward,book]
      split <;> omega
    simp only [spill,insideCount,excess,outside,List.map_cons,List.sum_cons] at ih ⊢
    rw [eq]
    omega

theorem signed_balance (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :
    signedNet ks t = 2*((insideCount start S ks t : Int) - outside start S ks t) +
      tailSum start S ks t + 2*held start S ks t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have line : orient k (net k t) =
        2*((inward k (book start S k t) : Int) - outward k (book start S k t)) +
        residualSign start S k t + 2*balance start S k t := by
      dsimp only [balance,residualSign,orient,inward,outward]
      split <;> omega
    simp only [signedNet,outside,insideCount,tailSum,held,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Twice the aggregate charge is determined by central traffic,
endpoint corrections, and outward overflow. This is an equality for
the original clipped counters, without an estimate on any of them. -/
theorem spill_identity (σ : SymbolField) (a n : Nat) (L S : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    2*(spill start S ks t : Int) =
      centralCount t + radius (W σ a).cell - radius (W σ (a+n)).cell -
      tailSum start S ks t - 2*held start S ks t +
      2*((outside start S ks t : Int) + excess start S ks t) := by
  intro t start ks
  have h := distance_net σ a n L (trace_stays σ a n L inside)
  have e := signed_balance start S ks t
  have d := directional_split start S ks t
  dsimp only [t,ks] at *
  omega

def tailAbs (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => (residualSign start S k t).natAbs).sum

def heldNegative (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :=
  (ks.map fun k => (-(balance start S k t)).toNat).sum

theorem endpoint_bounds (start : SymbolField) (S : List Cell) (ks : List LineKey) (t : List Event) :
    -tailSum start S ks t ≤ (tailAbs start S ks t : Int) ∧
    -held start S ks t ≤ (heldNegative start S ks t : Int) := by
  induction ks with
  | nil => simp [tailSum,tailAbs,held,heldNegative]
  | cons k ks ih =>
    simp only [tailSum,tailAbs,held,heldNegative,List.map_cons,List.sum_cons] at ih ⊢
    omega


/-- Upper bound with all terminal errors charged against the walk. No
inward counter and no assumption on the signs of the final endpoint
corrections are needed. -/
theorem conservative (σ : SymbolField) (a n : Nat) (L S : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) (r d : Nat) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    2*((gateBudget r d : Int) + spill start S ks t) ≤
      (r : Int) + centralCount t + radius (W σ a).cell + 4*(outside start S ks t : Int) +
        tailAbs start S ks t + 2*(heldNegative start S ks t : Int) := by
  intro t start ks
  have h := spill_identity σ a n L S inside
  have dir := (directional_split start S ks t).2
  have signs := endpoint_bounds start S ks t
  have finish : 0 ≤ radius (W σ (a+n)).cell := by unfold radius; omega
  dsimp only [t,start,ks,gateBudget] at *
  omega

/-- A direct sufficient test for the untouched-area inequality. -/
theorem budget_of_counts (σ : SymbolField) (a n : Nat) (L S : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) (r d : Nat) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let u := L.length-S.length
    (r : Int) + centralCount t + radius (W σ a).cell + 4*(outside start S ks t : Int) +
      tailAbs start S ks t + 2*(heldNegative start S ks t : Int) ≤ 2*(u : Int) →
    gateBudget r d + spill start S ks t ≤ u := by
  intro t start ks u cap
  have h := conservative σ a n L S inside r d
  dsimp only [t,start,ks] at cap
  change gateBudget r d + spill (W σ a).symbols S (otherLines (footprintLines L)) (trace σ a n) ≤ u
  omega

/-- If the terminal terms do not oppose the inward drift, the only
unbounded contributions are central traffic and outward overflow. -/
theorem budget_of_inward_finish (σ : SymbolField) (a n : Nat) (L S : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) (r d : Nat) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let u := L.length-S.length
    0 ≤ tailSum start S ks t + 2*held start S ks t →
    2*r ≤ u →
    2*((centralCount t : Int) + radius (W σ a).cell + 4*(outside start S ks t : Int)) ≤ 3*(u : Int) →
    gateBudget r d + spill start S ks t ≤ u := by
  intro t start ks u finish ret bound
  have h := spill_identity σ a n L S inside
  have dir := (directional_split start S ks t).2
  have pos : 0 ≤ radius (W σ (a+n)).cell := by unfold radius; omega
  dsimp only [t,start,ks,gateBudget] at *
  omega

/-- Apply the conservative test at the original discovery clocks. -/
theorem area_of_distance (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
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
    (r : Int) + centralCount t + radius (W σ (a+1)).cell + 4*(outside start S ks t : Int) +
      tailAbs start S ks t + 2*(heldNegative start S ks t : Int) ≤ 2*(u : Int) →
    gateBudget r d + spill start S ks t ≤ u ∧
    completionRange start S (footprintLines L) t ≤ 2*u ∧
    S.length + totalRange (footprintLines L) t / 2 ≤ 2*L.length := by
  intro t start S xs r d ks u contact small test
  have fee := budget_of_counts σ (a+1) n L S inside r d test
  exact ⟨fee,area_of_two_budgets σ hb hr a n first last away L inside contact small fee⟩

/-- Separate the frequency of outward charges per touched site from the
price of the two central lines per untouched site. The factors are fixed
parameters for a sufficient test, not laws of the dynamics. -/
theorem budget_of_sparse_outward (σ : SymbolField) (a n : Nat) (L S : List Cell)
    (inside : ∀ j < n, (W σ (a+j)).cell ∈ L) (r d : Nat) :
    let t := trace σ a n
    let start := (W σ a).symbols
    let ks := otherLines (footprintLines L)
    let u := L.length-S.length
    0 ≤ tailSum start S ks t + 2*held start S ks t →
    S.length ≤ 4*u →
    64*outside start S ks t ≤ S.length →
    4*((centralCount t : Int) + radius (W σ a).cell + r) ≤ 7*(u : Int) →
    gateBudget r d + spill start S ks t ≤ u := by
  intro t start ks u finish small sparse centre
  have h := spill_identity σ a n L S inside
  have dir := (directional_split start S ks t).2
  have pos : 0 ≤ radius (W σ (a+n)).cell := by unfold radius; omega
  dsimp only [t,start,ks,gateBudget] at *
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance
