import TurmiteLean.Parity.HeavyRoutes
import TurmiteLean.Parity.OlderSpacing

/-! Recover a closed physical excursion from an older offer. Both cut
clocks are genuine returns. The first and last pieces may be clipped
by the two discoveries. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

private theorem closed (σ : SymbolField) (hb : BlockAligned σ) (u v : Nat) (c : Cell)
    (lt : u < v) (left : (W σ u).cell = c) (right : (W σ v).cell = c)
    (gap : ∀ t, u < t → t < v → (W σ t).cell ≠ c)
    (even : parity ((W σ u).symbols c) = 0)
    (odd : lapIndex σ hb u % 2 ≠ lapIndex σ hb v % 2) :
    (W σ u).heading = (W σ v).heading := by
  have law := aligned_pair_law σ hb u v lt (right.trans left.symm)
    (by rw [left]; exact gap) (by rw [left]; exact even)
  have phase := W_symbols_of_no_departure σ (u+1) (v-(u+1)) c
    (fun j hj => gap _ (by omega) (by omega))
  rw [Nat.add_sub_of_le lt] at phase
  have update : (W σ (u+1)).symbols c = (W σ u).symbols c + 1 := by
    change (if c = (W σ u).cell then _ else _) = _
    rw [ite_eq_left left.symm]
    rfl
  have keep : ∀ s : Symbol, parity s = 0 → rotorOf (s+1) = rotorOf s := by decide
  have inj (r : Rotor) (d e : Side) : turn r d = turn r e → d = e := by
    cases r <;> cases d <;> cases e <;> decide
  unfold exitSide at law
  rw [ite_eq_right odd,right,left,phase,update,keep _ even] at law
  exact (inj _ _ _ law).symm

/-- A physical older offer starts before the preceding contact i.
It closes on the first read of its site in piece j. There are at
least two complete intervening laps and the endpoint poses agree. -/
theorem supplier_span (σ : SymbolField) (hb : BlockAligned σ)
    (a n m l i j : Nat) (S : List Cell) (k : LineKey) (c : Cell)
    (prior : a+n = returnTime σ hb.finiteRotorSupport i)
    (later : a+n+m = returnTime σ hb.finiteRotorSupport j)
    (between : i < j) (piece : Within σ hb (a+n+m) l j)
    (offer : c ∈ suppliers (W σ a).symbols S k (trace σ a n) (trace σ (a+n) m)
      (trace σ (a+n+m) l)) :
    ∃ u v, Opening σ a n c (outsideSign k) u ∧
      a+n+m ≤ v ∧ v < a+n+m+l ∧ (W σ v).cell = c ∧
      (∀ t, u < t → t < v → (W σ t).cell ≠ c) ∧
      lapIndex σ hb u < i ∧ lapIndex σ hb v = j ∧ lapIndex σ hb u + 3 ≤ j ∧
      (W σ u).heading = (W σ v).heading := by
  have hit : carriedAt (W σ a).symbols k (trace σ a n) (trace σ (a+n) m)
      (trace σ (a+n+m) l) c = 1 := by simpa using (List.mem_filter.mp offer).2
  obtain ⟨⟨u,op,odd⟩,skip,now⟩ := (release_iff σ hb a n m l j k c piece).mp hit
  obtain ⟨v,lo,hi,atC,first,_⟩ := first_read σ _ _ c now
  have idx := index_of_within σ hb _ _ _ v piece lo hi
  refine ⟨u,v,op,lo,hi,atC,?_⟩
  obtain ⟨_,lt,here,phase,_,last⟩ := op
  have gap (t : Nat) (lft : u < t) (rgt : t < v) : (W σ t).cell ≠ c := by
    by_cases h : t < a+n
    · exact last t lft h
    by_cases h' : t < a+n+m
    · exact (empty_iff σ _ _ c).mp skip t (by omega) h'
    · exact first t (by omega) rgt
  have start : lapIndex σ hb u < i := by
    have b : returnTime σ hb.finiteRotorSupport (lapIndex σ hb u) ≤ u :=
      (clock_in_lap σ hb u).choose_spec.1
    rcases Nat.lt_trichotomy (lapIndex σ hb u) i with h|eq|h
    · exact h
    · rw [eq] at b; omega
    · have := returnTime_lt_of_lt σ hb.finiteRotorSupport h
      omega
  exact ⟨gap,start,idx,by omega,closed σ hb u v c (by omega) here atC gap phase (by rwa [idx])⟩

/-- Darkness is relative to the whole gap starting at a. -/
def Dark (σ : SymbolField) (a n u v : Nat) :=
  ∀ c ∈ walkFootprint σ u v, 32 < departureCount σ a n c

/-- A dark excursion through the origin lies entirely in its heavy
component, even on the portion before the first visit to the origin. -/
theorem in_core (σ : SymbolField) (a n u v b : Nat)
    (lo : u ≤ b) (hi : b < v) (home : (W σ b).cell = (0,0))
    (dark : Dark σ a n u v) :
    ∀ c ∈ walkFootprint σ u v, Core (departureCount σ a n) c := by
  let N := departureCount σ a n
  have heavy (j : Nat) (l : u ≤ j) (r : j < v) : 32 < N (W σ j).cell :=
    dark _ (cell_mem_walkFootprint σ _ _ _ l r)
  have base : Core N (W σ b).cell := by
    have h := heavy b lo hi
    rw [home] at h ⊢
    exact .root h
  have near (j : Nat) : Adjacent (W σ (j+1)).cell (W σ j).cell :=
    ⟨_,(W_pred_cell σ j).symm⟩
  have left (k : Nat) (l : u ≤ b-k) : Core N (W σ (b-k)).cell := by
    induction k with
    | zero => exact base
    | succ k ih =>
      by_cases h : k < b
      · have prev := ih (by omega)
        rw [show b-k = b-(k+1)+1 by omega] at prev
        exact .step prev (near _) (heavy _ l (by omega))
      · rw [show b-(k+1) = b-k by omega]
        exact ih (by omega)
  have right (k : Nat) (r : b+k < v) : Core N (W σ (b+k)).cell := by
    induction k with
    | zero => exact base
    | succ k ih =>
      exact .step (ih (by omega)) (adjacency_symmetric (near (b+k)))
        (heavy _ (by omega) r)
  intro c hc
  obtain ⟨j,hj,rfl⟩ := (mem_walkFootprint σ u v c).mp hc
  rcases Nat.le_total (u+j) b with h|h
  · have p := left (b-(u+j)) (by omega)
    rwa [show b-(b-(u+j)) = u+j by omega] at p
  · have p := right (u+j-b) (by omega)
    rwa [show b+(u+j-b) = u+j by omega] at p

/-- A wholly heavy closed excursion has an extremal cell that needs
at least 31 other departures elsewhere in the gap. Its north and east
neighbours together need at least 14 departures, all outside the excursion. -/
theorem outside (σ : SymbolField) (a n u v : Nat) (lo : a ≤ u) (lt : u < v)
    (hi : v ≤ a+n) (same : (W σ u).cell = (W σ v).cell)
    (heading : (W σ u).heading = (W σ v).heading) (dark : Dark σ a n u v) :
    ∃ c ∈ walkFootprint σ u v,
      neighbour c .north ∉ walkFootprint σ u v ∧ neighbour c .east ∉ walkFootprint σ u v ∧
      departureCount σ u (v-u) c ≤ 2 ∧
      31 ≤ departureCount σ a (u-a) c + departureCount σ v (a+n-v) c ∧
      14 ≤ departureCount σ a n (neighbour c .north) +
           departureCount σ a n (neighbour c .east) := by
  obtain ⟨c,mem,north,east,_,count⟩ := extremal_cell_visits σ u v lt same heading
  change departureCount σ u (v-u) c = 1 ∨ departureCount σ u (v-u) c = 2 at count
  have add := departureCount_add σ a (u-a) (v-u) c
  have full := departureCount_add σ a (v-a) (a+n-v) c
  rw [show u-a+(v-u) = v-a by omega,show a+(u-a) = u by omega] at add
  rw [show v-a+(a+n-v) = n by omega,show a+(v-a) = v by omega] at full
  have high := dark c mem
  have cost := traffic σ a n c .north .east (by decide) (by decide)
  exact ⟨c,mem,north,east,by omega,by omega,by omega⟩

private theorem crossing (σ : SymbolField) (a n u v b : Nat) (c : Cell)
    (low : a ≤ u) (high : v ≤ a+n) (lo : u ≤ b) (hi : b < v)
    (home : (W σ b).cell = (0,0)) (mem : c ∈ walkFootprint σ u v)
    (far : ¬ Core (departureCount σ a n) c) :
    ∃ t, u ≤ t ∧ t < v ∧ (W σ t).cell ∈ pool 32 (trace σ a n) := by
  apply Classical.byContradiction
  intro none
  apply far
  apply in_core σ a n u v b lo hi home _ c mem
  intro x hx
  obtain ⟨k,hk,rfl⟩ := (mem_walkFootprint σ _ _ _).mp hx
  have pos : 0 < departureCount σ a n (W σ (u+k)).cell :=
    departureCount_pos σ a n _ (u+k-a) (by omega) (by rw [show a+(u+k-a) = u+k by omega])
  rcases Nat.lt_or_ge 32 (departureCount σ a n (W σ (u+k)).cell) with high|small
  · exact high
  · exact False.elim (none ⟨u+k,by omega,by omega,light σ a n _ pos small⟩)

/-- Each interval has consecutive reads of c and two distinct
origin returns in its interior. -/
structure Span (σ : SymbolField) (a n : Nat) (c : Cell) where
  u : Nat
  v : Nat
  start : a ≤ u
  stop : v < a+n
  first : (W σ u).cell = c
  last : (W σ v).cell = c
  next : ∀ t, u < t → t < v → (W σ t).cell ≠ c
  returns : ∃ i j, u < i ∧ i < j ∧ j ≤ v ∧ AtOrigin (W σ i) ∧ AtOrigin (W σ j)

/-- Construct the span on the same gap used to classify its sites.
The closing clock is included in the gap and excluded from the span. -/
theorem from_supplier (σ : SymbolField) (hb : BlockAligned σ)
    (a n m l r i j : Nat) (S : List Cell) (k : LineKey) (c : Cell)
    (prior : a+n = returnTime σ hb.finiteRotorSupport i)
    (later : a+n+m = returnTime σ hb.finiteRotorSupport j)
    (between : i < j) (piece : Within σ hb (a+n+m) l j)
    (offer : c ∈ suppliers (W σ a).symbols S k (trace σ a n) (trace σ (a+n) m)
      (trace σ (a+n+m) l)) :
    ∃ p : Span σ a (n+m+l+r) c, (W σ p.u).heading = (W σ p.v).heading ∧
      lapIndex σ hb p.u + 3 ≤ lapIndex σ hb p.v ∧
      directionSign (exitSide (W σ p.u)) = outsideSign k := by
  obtain ⟨u,v,op,lo,hi,atC,gap,_,idx,sep,eq⟩ :=
    supplier_span σ hb a n m l i j S k c prior later between piece offer
  obtain ⟨left,lt,here,_,sg,_⟩ := op
  have order := returnTime_lt_of_lt σ hb.finiteRotorSupport between
  have returns : ∃ x y, u < x ∧ x < y ∧ y ≤ v ∧ AtOrigin (W σ x) ∧ AtOrigin (W σ y) :=
    ⟨_,_,by rw [← prior]; exact lt,order,by rw [← later]; exact lo,
      atOrigin_W_returnTime σ hb i,atOrigin_W_returnTime σ hb j⟩
  exact ⟨⟨u,v,left,by omega,here,atC,gap,returns⟩,eq,by simpa only [idx] using sep,sg⟩

theorem two_crossings (σ : SymbolField) (a n : Nat) (c : Cell) (p : Span σ a n c)
    (heavy : 32 < departureCount σ a n c) (far : ¬ Core (departureCount σ a n) c) :
    ∃ x y, p.u < x ∧ x < y ∧ y < p.v ∧
      (W σ x).cell ∈ pool 32 (trace σ a n) ∧ (W σ y).cell ∈ pool 32 (trace σ a n) := by
  obtain ⟨i,j,ui,ij,jv,home,home'⟩ := p.returns
  have lo := p.start
  have hi := p.stop
  have absent : c ∉ pool 32 (trace σ a n) := by
    intro h
    have low := of_decide_eq_true (List.mem_filter.mp h).2
    rw [trace_count] at low
    omega
  obtain ⟨x,ux,xi,lx⟩ := crossing σ a n p.u (i+1) i c lo (by omega) (by omega)
    (by omega) home.1 (by simpa only [p.first] using cell_mem_walkFootprint σ p.u (i+1) p.u (by omega) (by omega)) far
  obtain ⟨y,jy,yv,ly⟩ := crossing σ a n j (p.v+1) j c (by omega) (by omega)
    (by omega) (by omega) home'.1
    (by simpa only [p.last] using cell_mem_walkFootprint σ j (p.v+1) p.v jv (by omega)) far
  have nx : x ≠ p.u := by intro e; rw [e,p.first] at lx; contradiction
  have ny : y ≠ p.v := by intro e; rw [e,p.last] at ly; contradiction
  exact ⟨x,y,by omega,by omega,by omega,lx,ly⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
