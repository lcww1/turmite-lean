import TurmiteLean.Parity.RingChoice

/-! Charge either end of one complete excursion, using its departure
from the origin component as the trip identifier. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

open Excursion

def Second (N : Cell → Nat) (z : Cell) :=
  0 < N z ∧ N z ≤ 32 ∧ ¬ Boundary N z ∧ ∃ y, Boundary N y ∧ Adjacent y z

/-- Clocks s and v are in the core. The step at s leaves it and
v is the first return. Both clocks must lie inside this gap. -/
structure Trip (σ : SymbolField) (a n s v : Nat) : Prop where
  start : a ≤ s
  stop : v < a+n
  leaves : s+1 < v
  departs : Core (departureCount σ a n) (W σ s).cell
  returns : Core (departureCount σ a n) (W σ v).cell
  absent : ∀ t, s < t → t < v → ¬ Core (departureCount σ a n) (W σ t).cell

variable {σ : SymbolField} {a n s v : Nat}

theorem Trip.unique {w : Nat} (p : Trip σ a n s v) (q : Trip σ a n s w) : v = w := by
  have := p.leaves
  have := q.leaves
  rcases Nat.lt_trichotomy v w with lt|eq|gt
  · exact False.elim (q.absent v (by omega) lt p.returns)
  · exact eq
  · exact False.elim (p.absent w (by omega) gt q.returns)

theorem Trip.separate {u w : Nat} (p : Trip σ a n s v) (q : Trip σ a n u w)
    (earlier : s < u) : v ≤ u := by
  exact Nat.le_of_not_lt (fun lt => p.absent u earlier lt q.departs)

/-- A light site past the first ring. The intervening sites from
the chosen end of the trip must all be in the first ring. -/
def EndSite (σ : SymbolField) (a n s : Nat) (back : Bool) (z : Cell) :=
  ∃ v t, Trip σ a n s v ∧ s+1 < t ∧ t+1 < v ∧ (W σ t).cell = z ∧
    departureCount σ a n z ≤ 32 ∧ ¬ Boundary (departureCount σ a n) z ∧
    ∀ j, (if back then t < j ∧ j < v else s < j ∧ j < t) →
      Boundary (departureCount σ a n) (W σ j).cell

def terminal (σ : SymbolField) (a n s : Nat) (z : Cell) :=
  EndSite σ a n s false z ∨ EndSite σ a n s true z

private theorem neighbour_next (σ : SymbolField) (t : Nat) :
    Adjacent (W σ t).cell (W σ (t+1)).cell := ⟨exitSide (W σ t),rfl⟩

theorem physical_second {b : Bool} {z : Cell} (h : EndSite σ a n s b z) :
    Second (departureCount σ a n) z := by
  obtain ⟨v,t,p,l,r,rfl,small,away,steps⟩ := h
  have lo := p.start
  have hi := p.stop
  have pos := departureCount_pos σ a n (W σ t).cell (t-a) (by omega)
    (by rw [show a+(t-a) = t by omega])
  refine ⟨pos,small,away,?_⟩
  cases b with
  | false =>
    have prev := neighbour_next σ (t-1)
    rw [show t-1+1 = t by omega] at prev
    exact ⟨_,steps (t-1) (by simp; omega),prev⟩
  | true =>
    exact ⟨_,steps (t+1) (by simp; omega),adjacency_symmetric (neighbour_next σ t)⟩

theorem end_unique {b : Bool} {x y : Cell} (hx : EndSite σ a n s b x)
    (hy : EndSite σ a n s b y) : x = y := by
  obtain ⟨v,t,p,l,r,rfl,_,xout,left⟩ := hx
  obtain ⟨w,u,q,g,h,rfl,_,yout,right⟩ := hy
  have := p.unique q
  subst w
  rcases Nat.lt_trichotomy t u with lt|eq|gt
  · cases b
    · exact False.elim (xout (right t (by simp; omega)))
    · exact False.elim (yout (left u (by simp; omega)))
  · rw [eq]
  · cases b
    · exact False.elim (yout (left u (by simp; omega)))
    · exact False.elim (xout (right t (by simp; omega)))

private theorem rep (b : Bool) (σ : SymbolField) (a n s : Nat) :
    ∃ x, ∀ y, EndSite σ a n s b y → y = x := by
  by_cases some : ∃ x, EndSite σ a n s b x
  · obtain ⟨x,h⟩ := some
    exact ⟨x,fun _ h' => end_unique h' h⟩
  · exact ⟨(0,0),fun y h => False.elim (some ⟨y,h⟩)⟩

theorem two_ends (σ : SymbolField) (a n : Nat) : TwoEnds (terminal σ a n) := by
  intro t
  obtain ⟨x,h⟩ := rep false σ a n t
  obtain ⟨y,g⟩ := rep true σ a n t
  exact ⟨x,y,fun z o => o.imp (h z) (g z)⟩

theorem Trip.ends (p : Trip σ a n s v) :
    Boundary (departureCount σ a n) (W σ (s+1)).cell ∧
    Boundary (departureCount σ a n) (W σ (v-1)).cell := by
  have lo := p.start
  have hi := p.stop
  have len := p.leaves
  have atEdge (t : Nat) (l : s < t) (r : t < v) (c : Cell)
      (core : Core (departureCount σ a n) c) (edge : Adjacent c (W σ t).cell) :
      Boundary (departureCount σ a n) (W σ t).cell := by
    have pos := departureCount_pos σ a n (W σ t).cell (t-a) (by omega)
      (by rw [show a+(t-a) = t by omega])
    exact ⟨pos,Nat.le_of_not_lt (fun big => p.absent t l r (.step core edge big)),c,core,edge⟩
  have prev := neighbour_next σ (v-1)
  rw [show v-1+1 = v by omega] at prev
  exact ⟨atEdge _ (by omega) len _ p.departs (neighbour_next σ s),
    atEdge _ (by omega) (by omega) _ p.returns (adjacency_symmetric prev)⟩

/-- The first non-boundary clock on the outward leg supplies a
terminal if the site is light. A detached heavy site can intervene. -/
theorem Trip.first (p : Trip σ a n s v) (t : Nat) (l : s < t) (r : t < v)
    (small : departureCount σ a n (W σ t).cell ≤ 32)
    (away : ¬ Boundary (departureCount σ a n) (W σ t).cell)
    (earlier : ∀ j, s < j → j < t → Boundary (departureCount σ a n) (W σ j).cell) :
    terminal σ a n s (W σ t).cell := by
  have ne : t ≠ s+1 := fun e => away (e.symm ▸ p.ends.1)
  have ne' : t ≠ v-1 := fun e => away (e.symm ▸ p.ends.2)
  exact .inl ⟨v,t,p,by omega,by omega,rfl,small,away,
    fun j h => earlier j h.1 h.2⟩

theorem Trip.last (p : Trip σ a n s v) (t : Nat) (l : s < t) (r : t < v)
    (small : departureCount σ a n (W σ t).cell ≤ 32)
    (away : ¬ Boundary (departureCount σ a n) (W σ t).cell)
    (later : ∀ j, t < j → j < v → Boundary (departureCount σ a n) (W σ j).cell) :
    terminal σ a n s (W σ t).cell := by
  have ne : t ≠ s+1 := fun e => away (e.symm ▸ p.ends.1)
  have ne' : t ≠ v-1 := fun e => away (e.symm ▸ p.ends.2)
  exact .inr ⟨v,t,p,by omega,by omega,rfl,small,away,
    fun j h => later j h.1 h.2⟩

/-- Count the two disjoint light rings from the measured departure counts. -/
noncomputable def ring (σ : SymbolField) (a n : Nat) (second : Bool) := by
  classical
  let N := departureCount σ a n
  exact (pool 32 (trace σ a n)).filter fun c => decide (if second then Second N c else Boundary N c)

theorem ring_area (σ : SymbolField) (a n : Nat) :
    (ring σ a n false).length + (ring σ a n true).length ≤ (pool 32 (trace σ a n)).length := by
  classical
  have nd : (pool 32 (trace σ a n)).Nodup := (distinct_keys _).filter _
  rw [← List.length_append]
  refine List.Nodup.length_le_of_subset ?_ ?_
  · apply List.nodup_append.mpr
    refine ⟨nd.filter _,nd.filter _,?_⟩
    intro x hx y hy eq
    subst y
    have first : Boundary (departureCount σ a n) x := by
      simpa using of_decide_eq_true (List.mem_filter.mp hx).2
    have other : Second (departureCount σ a n) x := by
      simpa using of_decide_eq_true (List.mem_filter.mp hy).2
    exact other.2.2.1 first
  · intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact (List.mem_filter.mp l).1
    · exact (List.mem_filter.mp r).1

theorem trip_credit (σ : SymbolField) (a n : Nat) (rs : List Row)
    (nd : (rs.map Prod.fst).Nodup) (valid : ∀ r ∈ rs, Valid (terminal σ a n) r) :
    (∃ xs, Select (rs.map Prod.snd) xs ∧ xs.Nodup ∧ xs.length = rs.length) ∧
      rs.length ≤ (ring σ a n true).length := by
  classical
  refine ⟨assign _ (two_ends σ a n) rs nd valid,?_⟩
  rw [← List.length_map (f:=Prod.fst) (as:=rs)]
  apply nd.length_le_of_subset
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have hit := (valid r hr).2.1
  have site : Second (departureCount σ a n) r.1 := hit.elim physical_second physical_second
  exact List.mem_filter.mpr ⟨light σ a n _ site.1 site.2.1,by simpa using site⟩

/-- When counting light sites on entire pieces does not already
suffice, a certificate can use either end of a trip. No disjointness
between the piece area and the rings is required. -/
theorem square_of_trips (σ : SymbolField) (a n H U : Nat)
    (supply : U < H*H → ∃ rs : List Row, (rs.map Prod.fst).Nodup ∧
      (∀ r ∈ rs, Valid (terminal σ a n) r) ∧ H*H - (ring σ a n false).length ≤ rs.length) :
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  rcases Nat.lt_or_ge U (H*H) with lt|ge
  · obtain ⟨rs,nd,valid,needed⟩ := supply lt
    have bound := (trip_credit σ a n rs nd valid).2
    omega
  · omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring
