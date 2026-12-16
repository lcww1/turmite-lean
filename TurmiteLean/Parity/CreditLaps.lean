import TurmiteLean.Parity.CreditRays

/-! Tests on the change mask of one canonical lap, including the
absolute clock and strict gap endpoint conditions for Exposes. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

variable {σ : SymbolField} {hb : BlockAligned σ} {a n i : Nat} {os : List Offer}

/-- If a double has a neighbour which is not single, that neighbour
is double too. Thus one witness propagates throughout its component
of the complement of the change mask. -/
theorem propagate {x y : Cell} (adj : Adjacent x y) (h : visitCount σ x = 2)
    (quiet : changed σ y = false) : visitCount σ y = 2 := by
  obtain ⟨d,rfl⟩ := adj
  rw [opposite_sum σ x d] at h
  have s : port σ x d = true := by
    cases e : port σ x d <;> cases f : port σ x d.opposite <;> simp_all
  rw [toggle σ _ d,across,s] at quiet
  rw [opposite_sum σ _ d,across,s]
  cases e : port σ (neighbour x d) d <;> simp_all

noncomputable def mask (σ : SymbolField) (i : Nat) (x : Cell) :=
  parity (lapIter i σ x) != parity (lapIter (i+1) σ x)

theorem masks (σ : SymbolField) (i : Nat) : mask σ i = changed (lapIter i σ) := by
  funext x
  rw [mask,lapIter_succ']
  rfl

def Inside (σ : SymbolField) (hb : BlockAligned σ) (a n i : Nat) :=
  a < returnTime σ hb.finiteRotorSupport i ∧
    returnTime σ hb.finiteRotorSupport (i+1) < a+n

theorem counts (σ : SymbolField) (hb : BlockAligned σ) (i : Nat) (x : Cell) :
    let T := returnTime σ hb.finiteRotorSupport i
    let lap := stageLap σ hb.finiteRotorSupport i
    departureCount σ T lap.length x = visitCount (lapIter i σ) x := by
  intro T lap
  rw [← lap.occurrences_eq_visitCount]
  unfold departureCount Lap.occurrences
  apply List.countP_congr
  intro j hj
  have pos : incoming (W σ (T+j)) = itinerary (lapIter i σ) j := by
    unfold T
    rw [W_returnTime_add σ hb]
    exact (prefix_invariant _ _ _ lap (stageH1 σ hb i) j
      (Nat.le_of_lt (List.mem_range.mp hj))).head
  have cell : (W σ (T+j)).cell = (itinerary (lapIter i σ) j).cell :=
    congrArg HalfEdge.cell pos
  simp only [cell]

theorem twice_iff (inside : Inside σ hb a n i) (x : Cell) :
    (∃ t u, Twice σ hb a n i x t u) ↔ visitCount (lapIter i σ) x = 2 := by
  let T := returnTime σ hb.finiteRotorSupport i
  let L := (stageLap σ hb.finiteRotorSupport i).length
  have eq : departureCount σ T L x = visitCount (lapIter i σ) x := counts σ hb i x
  change a < T ∧ T+L < a+n at inside
  constructor
  · rintro ⟨t,u,h⟩
    have ht : T ≤ t ∧ t < T+L := h.first
    have hu : T ≤ u ∧ u < T+L := h.second
    have := h.before
    have pos := departureCount_pos σ T (u-T) x (t-T) (by omega)
      (by rw [Nat.add_sub_of_le ht.1]; exact h.left)
    have more := departureCount_succ_of_eq σ T (u-T) x
      (by rw [Nat.add_sub_of_le hu.1]; exact h.right)
    have both := departureCount_add σ T (u-T+1) (L-(u-T+1)) x
    rw [Nat.add_sub_of_le (by omega : u-T+1 ≤ L)] at both
    have := visitCount_le_two (lapIter i σ) x
    omega
  · intro two
    obtain ⟨j,hj,xj,cj⟩ := exists_departure_with_count σ T x L 0 (by omega)
    obtain ⟨k,hk,xk,ck⟩ := exists_departure_with_count σ T x L 1 (by omega)
    have lt : j < k := by
      by_cases h : j < k
      · exact h
      have after := departureCount_add σ T k (j-k) x
      rw [Nat.add_sub_of_le (by omega : k ≤ j)] at after
      omega
    have on (m : Nat) (hm : m < L) : OnLap σ hb i (T+m) :=
      show T ≤ T+m ∧ T+m < T+L from by omega
    exact ⟨T+j,T+k,on j hj,on k hk,by omega,by omega,by omega,xj,xk⟩

def Coincides (σ : SymbolField) (a n : Nat) (os : List Offer) (test : Cell → Prop)
    (z : Cell) :=
  let N := departureCount σ a n
  (∃ c ∈ (active σ a n os).flatMap Offer.sites, test c) ∧
    ∃ x, test x ∧ Adjacent x z ∧ N z ≤ 32 ∧ (Core N x ∨ (Boundary N x ∧ ¬ Boundary N z))

/-- Supplier and centre may use different axes. Only changes at other
cells are required to decide whether a given site is double. -/
theorem exposes_iff (inside : Inside σ hb a n i) (z : Cell) :
    Exposes σ hb a n os i z ↔
    Coincides σ a n os (fun x => ∃ d, Bracket (mask σ i) x d) z := by
  have same (x : Cell) : (∃ d, Bracket (mask σ i) x d) ↔ ∃ t u, Twice σ hb a n i x t u := by
    rw [twice_iff inside,masks]
    exact ⟨fun ⟨d,h⟩ => (bracket_iff (stageLap σ hb.finiteRotorSupport i) x d).mp h,
      fun h => ⟨.east,(bracket_iff (stageLap σ hb.finiteRotorSupport i) x _).mpr h⟩⟩
  simp only [Exposes,Coincides,same,exists_and_right]

/-- Propagation from one known double, along a chain avoiding the
single sites. Each step need only check the new cell. -/
inductive Chain (f : Cell → Bool) (x : Cell) : Cell → Prop
  | start : Chain f x x
  | step {u v} : Chain f x u → Adjacent u v → f v = false → Chain f x v

theorem chain_forces {x y : Cell} (path : Chain (changed σ) x y)
    (start : visitCount σ x = 2) : visitCount σ y = 2 := by
  induction path with
  | start => exact start
  | step _ adj free ih => exact propagate adj ih free

/-- A single supplier bracket and a chain of unchanged sites ending
at a suitable centre suffice. Separate components can also coincide. -/
theorem linked {c x z : Cell} {d : Side} (inside : Inside σ hb a n i)
    (supplier : c ∈ (active σ a n os).flatMap Offer.sites)
    (source : Bracket (mask σ i) c d) (path : Chain (mask σ i) c x)
    (adj : Adjacent x z) (low : departureCount σ a n z ≤ 32)
    (side : Core (departureCount σ a n) x ∨
      (Boundary (departureCount σ a n) x ∧ ¬ Boundary (departureCount σ a n) z)) :
    Exposes σ hb a n os i z := by
  rw [exposes_iff inside]
  refine ⟨⟨c,supplier,d,source⟩,x,⟨d,?_⟩,adj,low,side⟩
  rw [masks] at source path ⊢
  have lap := stageLap σ hb.finiteRotorSupport i
  exact (bracket_iff lap x d).mpr (chain_forces path ((bracket_iff lap c d).mp source))

/-- A radius cut only limits distances to singles. Determining the
parity of the endpoints' ranks still uses the whole line. -/
def Near (f : Cell → Bool) (x : Cell) (d : Side) (r : Nat) :=
  ∃ k, 0 < k ∧ k ≤ r ∧ f (move x d k) = true

def Short (f : Cell → Bool) (x : Cell) (r : Nat) :=
  ∃ d, Bracket f x d ∧ Near f x d r ∧ Near f x d.opposite r

theorem short_forces (inside : Inside σ hb a n i) (r : Nat) (z : Cell)
    (h : Coincides σ a n os (fun x => Short (mask σ i) x r) z) :
    Exposes σ hb a n os i z := by
  rw [exposes_iff inside]
  obtain ⟨⟨c,mem,d,b,_⟩,x,⟨e,b',_⟩,rest⟩ := h
  exact ⟨⟨c,mem,d,b⟩,x,⟨e,b'⟩,rest⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
