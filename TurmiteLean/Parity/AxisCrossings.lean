import TurmiteLean.Parity.AxisEdges

/-!
# The finite origin itinerary crosses the mirror line exactly twice; crossing directions; axis exclusion

Everything in this module needs only a reflection-invariant symbol field and a finite lap witness
`lap : Lap σ` (the minimal positive period of the frozen itinerary of the axis edge); no actual-history
hypothesis enters — those enter in `AxisHistory.lean`.

**Fixed points.** By `reflectEntry_itinerary` (ς(m_n) = m_{L−n}) and the injectivity of the itinerary within
one period, an itinerary element m_n with 0 ≤ n < L is fixed by the entry-preserving reflection iff n = 0 or
2n = L (`itinerary_fixed_iff`); by `reflectEntry_fixed_iff` these are exactly the indices whose midpoint lies
on the mirror line (`itinerary_onMirrorLine_iff`).

**The discrete cut argument.** `AboveLine` changes along the itinerary exactly at the on-line indices
(`aboveLine_itinerary_succ`, from `aboveLine_step`), so it is constant on an index interval containing no
on-line index (`aboveLine_const`). Starting above the line at m₀ = e₀ and returning to it at m_L = e₀, the
number of side changes over 1 ≤ j ≤ L is even; the on-line indices there are L and, if L is even, L/2 —
so L is EVEN (`lap_even`), the first half 0 ≤ n < L/2 lies above the line (`aboveLine_first_half`: rows
≥ 0), the second half L/2 ≤ n < L below it (`belowLine_second_half`: rows ≤ −1). The crossing at index 0
is northward (m₀ = e₀ enters the origin cell from below, `first_crossing`); the crossing at L/2 is
southward: it lands on the partner of an axis edge in row −1 (`second_crossing`), whose column is ODD by the
entry status of an itinerary element (`second_crossing_odd`), hence a physical edge distinct from the axis
edge (`crossing_edges_distinct`). The closing occurrence at index L is the axis edge of index 0, not a
third crossing. Nothing is inferred about the sign of the odd column.

**Exclusion.** A nonzero even-column axis edge e_k is an entry half-edge on the line; if it lay on the
origin curve it would be an itinerary element m_n with n < L (`Lap.onGamma_entry_iff`), hence n = 0 — but
then k = 0 — or n = L/2 — but m_{L/2} is a north half-edge and e_k a south one. So e_k is not on the
distinguished origin component (`axis_exclusion`), and neither is its partner (`axis_exclusion_cross`,
membership being a property of the physical edge). No zero parity is assumed anywhere.
-/

namespace TurmiteLean.Parity
open Classical

section Geometric
variable {σ : SymbolField}

/-! ## Fixed points of the reflection along the itinerary -/

/-- Within one period, an itinerary element is fixed by the entry-preserving reflection iff its index is 0
or half the period. -/
theorem itinerary_fixed_iff (hρ : ReflInvariant σ) (lap : Lap σ) (n : Nat) (hn : n < lap.length) :
    reflectEntry (itinerary σ n) = itinerary σ n ↔ (n = 0 ∨ 2 * n = lap.length) := by
  rw [reflectEntry_itinerary hρ lap n (Nat.le_of_lt hn)]
  constructor
  · intro h
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      have := lap.injective (lap.length - n) n (by omega) hn h
      omega
  · rintro (h0 | h2)
    · subst h0
      rw [Nat.sub_zero, lap.period]
      rfl
    · have h' : lap.length - n = n := by omega
      rw [h']

/-- Within one period, the itinerary midpoint lies on the mirror line exactly at index 0 and at half the
period. -/
theorem itinerary_onMirrorLine_iff (hρ : ReflInvariant σ) (lap : Lap σ) (n : Nat) (hn : n < lap.length) :
    OnMirrorLine (itinerary σ n) ↔ (n = 0 ∨ 2 * n = lap.length) := by
  rw [← reflectEntry_fixed_iff]
  exact itinerary_fixed_iff hρ lap n hn

/-! ## The discrete cut argument -/

theorem aboveLine_itinerary_zero (σ : SymbolField) : AboveLine (itinerary σ 0) := aboveLine_axisEdge

theorem onMirrorLine_itinerary_zero (σ : SymbolField) : OnMirrorLine (itinerary σ 0) := onMirrorLine_axisEdge

/-- The side changes along the itinerary exactly at the on-line indices. -/
theorem aboveLine_itinerary_succ (σ : SymbolField) (n : Nat) :
    AboveLine (itinerary σ (n + 1)) ↔ (AboveLine (itinerary σ n) ↔ ¬ OnMirrorLine (itinerary σ (n + 1))) :=
  aboveLine_step (tiling σ) (itinerary σ n)

/-- The side is constant over an index interval containing no on-line index. -/
theorem aboveLine_const (σ : SymbolField) (a : Nat) : ∀ (d : Nat),
    (∀ j, a < j → j ≤ a + d → ¬ OnMirrorLine (itinerary σ j)) →
    (AboveLine (itinerary σ (a + d)) ↔ AboveLine (itinerary σ a))
  | 0, _ => Iff.rfl
  | d + 1, h => by
    have h1 := aboveLine_itinerary_succ σ (a + d)
    have hnl : ¬ OnMirrorLine (itinerary σ (a + d + 1)) := h (a + d + 1) (by omega) (by omega)
    have h2 := aboveLine_const σ a d (fun j hj1 hj2 => h j hj1 (by omega))
    show AboveLine (itinerary σ (a + d + 1)) ↔ _
    rw [h1]
    constructor
    · intro hh
      exact h2.mp (hh.mpr hnl)
    · intro ha
      exact ⟨fun _ => hnl, fun _ => h2.mpr ha⟩

/-- **The lap length is even.** -/
theorem lap_even (hρ : ReflInvariant σ) (lap : Lap σ) : lap.length % 2 = 0 := by
  apply Classical.byContradiction
  intro hodd
  have hnone : ∀ j, 0 < j → j ≤ 0 + (lap.length - 1) → ¬ OnMirrorLine (itinerary σ j) := by
    intro j hj1 hj2 hl
    have := (itinerary_onMirrorLine_iff hρ lap j (by omega)).mp hl
    omega
  have hc := aboveLine_const σ 0 (lap.length - 1) hnone
  rw [Nat.zero_add] at hc
  have hA : AboveLine (itinerary σ (lap.length - 1)) := hc.mpr (aboveLine_itinerary_zero σ)
  have hstep := aboveLine_itinerary_succ σ (lap.length - 1)
  have hLeq : lap.length - 1 + 1 = lap.length := by have := lap.positive; omega
  rw [hLeq] at hstep
  have hL : AboveLine (itinerary σ lap.length) := by
    rw [lap.period]
    exact aboveLine_axisEdge
  have hon : OnMirrorLine (itinerary σ lap.length) := by
    rw [lap.period]
    exact onMirrorLine_axisEdge
  exact ((hstep.mp hL).mp hA) hon

/-- The half period, with 2 · half = L and half > 0. -/
theorem lap_half (hρ : ReflInvariant σ) (lap : Lap σ) : ∃ h, lap.length = 2 * h ∧ 0 < h := by
  have he := lap_even hρ lap
  have hp := lap.positive
  exact ⟨lap.length / 2, by omega, by omega⟩

/-- **The first half lies above the line**: for 2n < L the cell of m_n is in a row ≥ 0. -/
theorem aboveLine_first_half (hρ : ReflInvariant σ) (lap : Lap σ) (n : Nat) (hn : 2 * n < lap.length) :
    AboveLine (itinerary σ n) := by
  have hnone : ∀ j, 0 < j → j ≤ 0 + n → ¬ OnMirrorLine (itinerary σ j) := by
    intro j hj1 hj2 hl
    have := (itinerary_onMirrorLine_iff hρ lap j (by omega)).mp hl
    omega
  have hc := aboveLine_const σ 0 n hnone
  rw [Nat.zero_add] at hc
  exact hc.mpr (aboveLine_itinerary_zero σ)

/-- The midpoint at half the period lies on the line. -/
theorem onMirrorLine_half (hρ : ReflInvariant σ) (lap : Lap σ) (h : Nat) (hL : lap.length = 2 * h) (hpos : 0 < h) :
    OnMirrorLine (itinerary σ h) :=
  (itinerary_onMirrorLine_iff hρ lap h (by omega)).mpr (Or.inr (by omega))

/-- At half the period the itinerary is below the line. -/
theorem belowLine_half (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1)) :
    ¬ AboveLine (itinerary σ (m + 1)) := by
  have ha : AboveLine (itinerary σ m) := aboveLine_first_half hρ lap m (by omega)
  have hon : OnMirrorLine (itinerary σ (m + 1)) := onMirrorLine_half hρ lap (m + 1) hL (by omega)
  have hstep := aboveLine_itinerary_succ σ m
  intro hA
  exact ((hstep.mp hA).mp ha) hon

/-- **The second half lies below the line**: for L/2 ≤ n < L the cell of m_n is in a row ≤ −1. -/
theorem belowLine_second_half (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1))
    (n : Nat) (h1 : m + 1 ≤ n) (hn : n < lap.length) : ¬ AboveLine (itinerary σ n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hnone : ∀ j, m + 1 < j → j ≤ m + 1 + d → ¬ OnMirrorLine (itinerary σ j) := by
    intro j hj1 hj2 hl
    have := (itinerary_onMirrorLine_iff hρ lap j (by omega)).mp hl
    omega
  have hc := aboveLine_const σ (m + 1) d hnone
  intro hA
  exact belowLine_half hρ lap m hL (hc.mp hA)

/-! ## Crossing directions -/

/-- The crossing at index 0 is northward: m₀ is the axis edge, entering the origin cell (row 0) through its
south side. -/
theorem first_crossing (σ : SymbolField) :
    itinerary σ 0 = axisHalfEdge 0 ∧ (itinerary σ 0).cell.2 = 0 ∧ (itinerary σ 0).side = .south :=
  ⟨rfl, rfl, rfl⟩

/-- **The crossing at half the period is southward**: m_{L/2} is the north half-edge of a cell in row −1,
below m_{L/2 − 1}, whose cell is in row 0 — the partner of an axis edge. -/
theorem second_crossing (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1)) :
    (itinerary σ (m + 1)).cell.1 = (itinerary σ m).cell.1 ∧ (itinerary σ (m + 1)).cell.2 = -1 ∧
      (itinerary σ (m + 1)).side = .north ∧ (itinerary σ m).cell.2 = 0 :=
  step_southward (tiling σ) (itinerary σ m) (aboveLine_first_half hρ lap m (by omega))
    (belowLine_half hρ lap m hL)

/-- The second crossing is the partner of an axis edge. -/
theorem second_crossing_eq (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1)) :
    itinerary σ (m + 1) = cross (axisHalfEdge (itinerary σ (m + 1)).cell.1) := by
  obtain ⟨_, hrow, hside, _⟩ := second_crossing hρ lap m hL
  rw [cross_axisHalfEdge]
  apply halfEdge_eq_of
  · apply Prod.ext
    · rfl
    · exact hrow
  · exact hside

/-- **The second crossing has an odd column** (an itinerary element is an entry half-edge). Nothing is
inferred about its sign. -/
theorem second_crossing_odd (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1)) :
    (itinerary σ (m + 1)).cell.1 % 2 = 1 := by
  have he := itinerary_entry σ (m + 1)
  rw [second_crossing_eq hρ lap m hL] at he
  exact (isEntry_cross_axisHalfEdge_iff _).mp he

/-- **The two crossing edges are distinct physical edges**: the second crossing's column is odd, hence not 0. -/
theorem crossing_edges_distinct (hρ : ReflInvariant σ) (lap : Lap σ) (m : Nat) (hL : lap.length = 2 * (m + 1)) :
    (itinerary σ (m + 1)).cell.1 ≠ 0 := by
  have := second_crossing_odd hρ lap m hL
  omega

/-- The closing occurrence at index L is the axis edge of index 0: not a third crossing. -/
theorem closing_occurrence (lap : Lap σ) : itinerary σ lap.length = itinerary σ 0 := by
  rw [lap.period]
  rfl

/-! ## The exclusion lemma -/

/-- **Axis exclusion.** A nonzero even-column axis edge is not on the distinguished origin component. -/
theorem axis_exclusion (hρ : ReflInvariant σ) (lap : Lap σ) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ OnGamma σ (axisHalfEdge k) := by
  intro hg
  have he : TruchetOrientation.isEntry (axisHalfEdge k) = true := (isEntry_axisHalfEdge_iff k).mpr hk
  obtain ⟨n, hn, hit⟩ := (lap.onGamma_entry_iff _ he).mp hg
  have hon : OnMirrorLine (itinerary σ n) := by
    rw [hit]
    exact onMirrorLine_axisHalfEdge k
  rcases (itinerary_onMirrorLine_iff hρ lap n hn).mp hon with h0 | h2
  · subst h0
    have hcol : (itinerary σ 0).cell.1 = (axisHalfEdge k).cell.1 := congrArg (fun p : LatticeHalfEdge => p.cell.1) hit
    exact hk0 hcol.symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hside := (second_crossing hρ lap m (by omega)).2.2.1
    rw [hit] at hside
    cases hside

/-- The partner representative of such an edge is not on the origin component either. -/
theorem axis_exclusion_cross (hρ : ReflInvariant σ) (lap : Lap σ) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) :
    ¬ OnGamma σ (cross (axisHalfEdge k)) := by
  rw [onGamma_axisHalfEdge_cross_iff]
  exact axis_exclusion hρ lap k hk hk0

/-- The itinerary never visits a nonzero even-column axis edge in either representative. -/
theorem itinerary_ne_axis (hρ : ReflInvariant σ) (lap : Lap σ) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) (n : Nat) :
    itinerary σ n ≠ axisHalfEdge k ∧ itinerary σ n ≠ cross (axisHalfEdge k) := by
  constructor
  · intro h
    apply axis_exclusion hρ lap k hk hk0
    rw [← h]
    exact itinerary_onGamma σ n
  · intro h
    apply axis_exclusion_cross hρ lap k hk hk0
    rw [← h]
    exact itinerary_onGamma σ n

end Geometric

end TurmiteLean.Parity
