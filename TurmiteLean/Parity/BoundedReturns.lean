import TurmiteLean.Parity.FiniteProjection

/-!
# Return recognition, departure and bounded representative returns

* `atOrigin_iff_returnTime`: the origin encounters with heading north are exactly the return times (the reviewed
  `atOrigin_W_returnTime` and `returns_complete`). `odd_return_iff`, `odd_return_iff_axis`: at such an encounter the
  axis-edge counter parity is 1 exactly at the odd returns (`history_origin_label`). No phase bit and no index is
  supplied; the time determines the index (`returnTime_inj`).
* `departure_excludes`, `pending_arrival_excluded`, `departure_excludes_encounters`, `departure_excludes_returns`:
  once the head stands on a cell outside D, no positive time from then on, the pending arrival itself included, is
  an origin encounter (a return) whose visited set is exactly D.
* The zero return, explicitly (`zero_return`, `zero_return_presentation`, `presentation_nil_iff`,
  `zero_return_bound`): T₀ = 0 with the empty visited set and the head outside it. It is the only return presented
  by the empty list, the only one exempt from the departure exclusion, and its own bounded representative.
* `least_projection_time`: the least time n₀ ≤ T whose projection on L equals that at T lies within S(|L|). The
  repetition of the COMPLETE projection is transported (`projEq_run`), not a repetition of rotors.
* `bounded_representative` (L8 of Appendix C of the finite-reduction audit) and its block-aligned form: every return
  T_j, with L presenting its visited set, has a representative return T_{j'} < S(|L|) + 1 with j' ≡ j (mod 2), the
  same full symbol field, the same full visited set and the same crossing parity at every half-edge. Equality
  outside the cells of L comes from `before_departure`.

No bound on T_j or on j is inferred: only the representative is bounded.
-/

namespace TurmiteLean.Parity

/-- **Return recognition.** The origin encounters with heading north are exactly the return times. -/
theorem atOrigin_iff_returnTime (σ₀ : SymbolField) (hb : BlockAligned σ₀) (n : Nat) :
    AtOrigin (W σ₀ n) ↔ ∃ i, n = returnTime σ₀ hb.finiteRotorSupport i := by
  constructor
  · exact returns_complete σ₀ hb n
  · rintro ⟨i, rfl⟩
    exact atOrigin_W_returnTime σ₀ hb i

/-- Return recognition for the blank start. -/
theorem blank_atOrigin_iff_returnTime (n : Nat) :
    AtOrigin (W blank n) ↔ ∃ i, n = returnTime blank blank_blockAligned.finiteRotorSupport i :=
  atOrigin_iff_returnTime blank blank_blockAligned n

/-- **Odd returns from the axis bit.** At an origin encounter the axis-edge counter parity is 1 exactly when the
encounter is an odd return; no phase bit and no index is supplied. -/
theorem odd_return_iff (σ₀ : SymbolField) (hb : BlockAligned σ₀) (n : Nat) (hat : AtOrigin (W σ₀ n)) :
    (W σ₀ n).counters axisEdge % 2 = 1 ↔ ∃ i, i % 2 = 1 ∧ n = returnTime σ₀ hb.finiteRotorSupport i := by
  obtain ⟨i, rfl⟩ := returns_complete σ₀ hb n hat
  rw [history_origin_label σ₀ hb i]
  constructor
  · intro h
    exact ⟨i, h, rfl⟩
  · rintro ⟨i', hi', he⟩
    have h := history_origin_label σ₀ hb i'
    rw [← he, history_origin_label σ₀ hb i] at h
    exact h.trans hi'

/-- The odd returns are exactly the times at which the head is at the origin heading north with axis bit 1. -/
theorem odd_return_iff_axis (σ₀ : SymbolField) (hb : BlockAligned σ₀) (n : Nat) :
    (AtOrigin (W σ₀ n) ∧ (W σ₀ n).counters axisEdge % 2 = 1) ↔
      ∃ i, i % 2 = 1 ∧ n = returnTime σ₀ hb.finiteRotorSupport i := by
  constructor
  · rintro ⟨hat, hax⟩
    exact (odd_return_iff σ₀ hb n hat).mp hax
  · rintro ⟨i, hi, rfl⟩
    exact ⟨atOrigin_W_returnTime σ₀ hb i, (history_origin_label σ₀ hb i).trans hi⟩

/-- Odd-return recognition for the blank start. -/
theorem blank_odd_return_iff_axis (n : Nat) :
    (AtOrigin (W blank n) ∧ (W blank n).counters axisEdge % 2 = 1) ↔
      ∃ i, i % 2 = 1 ∧ n = returnTime blank blank_blockAligned.finiteRotorSupport i :=
  odd_return_iff_axis blank blank_blockAligned n

/-- Return times are strictly increasing in the index. -/
theorem returnTime_lt_of_lt (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) {i i' : Nat} (h : i < i') :
    returnTime σ₀ hs i < returnTime σ₀ hs i' := by
  induction i' with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
    · exact Nat.lt_trans (ih h') (returnTime_lt σ₀ hs i')
    · rw [h']
      exact returnTime_lt σ₀ hs i'

/-- The time of a return determines its index. -/
theorem returnTime_inj (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) {i i' : Nat}
    (h : returnTime σ₀ hs i = returnTime σ₀ hs i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with h' | h' | h'
  · exact absurd h (Nat.ne_of_lt (returnTime_lt_of_lt σ₀ hs h'))
  · exact h'
  · exact absurd h.symm (Nat.ne_of_lt (returnTime_lt_of_lt σ₀ hs h'))

/-- A return time is positive exactly at a positive index. -/
theorem returnTime_pos_iff (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) (i : Nat) :
    0 < returnTime σ₀ hs i ↔ 0 < i := by
  constructor
  · intro h
    cases i with
    | zero =>
      rw [returnTime_zero] at h
      exact absurd h (Nat.lt_irrefl 0)
    | succ i => exact Nat.succ_pos i
  · intro h
    exact Nat.lt_of_lt_of_le h (returnTime_ge σ₀ hs i)

/-- **The zero return.** T₀ = 0, nothing is visited, and the head is at the origin heading north. -/
theorem zero_return (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) :
    returnTime σ₀ hs 0 = 0 ∧ (W σ₀ (returnTime σ₀ hs 0)).visited = emptyVisited ∧
      AtOrigin (W σ₀ (returnTime σ₀ hs 0)) :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩⟩

/-- The zero return is presented by the empty list, and its head lies outside it: it is the only return exempt from
the departure exclusion below (whose positive-time hypothesis it fails) and the only one whose visited set omits the
origin. -/
theorem zero_return_presentation (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) :
    (∀ x : Cell, (W σ₀ (returnTime σ₀ hs 0)).visited x = true ↔ x ∈ ([] : List Cell)) ∧
      (W σ₀ (returnTime σ₀ hs 0)).cell ∉ ([] : List Cell) := by
  refine ⟨fun x => ?_, List.not_mem_nil⟩
  constructor
  · intro h
    exact absurd (show false = true from h) (by decide)
  · intro h
    exact absurd h List.not_mem_nil

/-- Exactly the positive returns contain the origin in their visited set. -/
theorem origin_visited_returnTime_iff (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) (i : Nat) :
    (W σ₀ (returnTime σ₀ hs i)).visited (0, 0) = true ↔ 0 < i := by
  constructor
  · intro h
    cases i with
    | zero => exact absurd (show false = true from h) (by decide)
    | succ i => exact Nat.succ_pos i
  · intro h
    exact origin_visited_returnTime σ₀ hs h

/-- A list presenting the visited set at a return is empty exactly at the zero return. -/
theorem presentation_nil_iff (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) (j : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hs j)).visited x = true ↔ x ∈ L) : L = [] ↔ j = 0 := by
  constructor
  · intro hnil
    apply Classical.byContradiction
    intro hj
    have h := (hL (0, 0)).mp ((origin_visited_returnTime_iff σ₀ hs j).mpr (Nat.pos_of_ne_zero hj))
    rw [hnil] at h
    exact absurd h List.not_mem_nil
  · intro hj
    subst hj
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact absurd (show false = true from (hL x).mpr hx) (by decide)

/-- The zero return against the empty list, explicitly: T₀ = 0 lies below the bound 0 · 2 ^ (7 · 0 + 2) + 1 = 1
computed from the empty list, so the zero return is its own bounded representative. -/
theorem zero_return_bound (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) :
    returnTime σ₀ hs 0 < ([] : List Cell).length * 2 ^ (7 * ([] : List Cell).length + 2) + 1 := by
  rw [returnTime_zero]
  exact Nat.zero_lt_succ _

/-- **Departure.** Once the head stands on a cell outside D, the visited set at every later time differs from D. -/
theorem departure_excludes (σ₀ : SymbolField) (D : Cell → Prop) (n : Nat) (hout : ¬ D (W σ₀ n).cell) :
    ∀ n' : Nat, n < n' → ¬ ∀ x : Cell, (W σ₀ n').visited x = true ↔ D x := by
  intro n' hn' hD
  exact hout ((hD _).mp (occupied_visited σ₀ hn'))

/-- **The pending arrival.** A positive time with the head outside D is not an origin encounter with visited set
D. -/
theorem pending_arrival_excluded (σ₀ : SymbolField) (D : Cell → Prop) (n : Nat) (hout : ¬ D (W σ₀ n).cell)
    (hpos : 0 < n) : ¬ (AtOrigin (W σ₀ n) ∧ ∀ x : Cell, (W σ₀ n).visited x = true ↔ D x) := by
  rintro ⟨hat, hD⟩
  apply hout
  rw [hat.1]
  exact (hD _).mp (origin_visited σ₀ hpos)

/-- **Departure, combined.** Once the head stands on a cell outside D, no positive time from then on — the pending
arrival included — is an origin encounter whose visited set is exactly D. -/
theorem departure_excludes_encounters (σ₀ : SymbolField) (D : Cell → Prop) (n : Nat) (hout : ¬ D (W σ₀ n).cell) :
    ∀ n' : Nat, n ≤ n' → 0 < n' → ¬ (AtOrigin (W σ₀ n') ∧ ∀ x : Cell, (W σ₀ n').visited x = true ↔ D x) := by
  intro n' hle hpos
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact fun hc => departure_excludes σ₀ D n hout n' h hc.2
  · subst h
    exact pending_arrival_excluded σ₀ D n hout hpos

/-- **Departure excludes every later return with visited set exactly D**, the pending arrival included. -/
theorem departure_excludes_returns (σ₀ : SymbolField) (hb : BlockAligned σ₀) (D : Cell → Prop) (n : Nat)
    (hout : ¬ D (W σ₀ n).cell) (i : Nat) (hle : n ≤ returnTime σ₀ hb.finiteRotorSupport i)
    (hpos : 0 < returnTime σ₀ hb.finiteRotorSupport i) :
    ¬ ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ D x :=
  fun hD => departure_excludes_encounters σ₀ D n hout _ hle hpos ⟨atOrigin_W_returnTime σ₀ hb i, hD⟩

/-- Before a positive return, and at it, the head is on a cell visited at the return. -/
theorem head_visited_upto_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat)
    (hpos : 0 < returnTime σ₀ hb.finiteRotorSupport j) (k : Nat) (hk : k ≤ returnTime σ₀ hb.finiteRotorSupport j) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).visited (W σ₀ k).cell = true := by
  rcases Nat.lt_or_eq_of_le hk with h | h
  · exact occupied_visited σ₀ h
  · rw [h, (atOrigin_W_returnTime σ₀ hb j).1]
    exact origin_visited σ₀ hpos

/-- **The transport of the complete projection.** If the head stays in the cells of L before time T, the least time
n₀ ≤ T whose projection on L equals that at T lies within S = |L| · 2 ^ (7 · |L| + 2). -/
theorem least_projection_time (σ₀ : SymbolField) (L : List Cell) (T : Nat)
    (hin : ∀ k, k < T → (W σ₀ k).cell ∈ L) :
    ∃ n₀, n₀ ≤ T ∧ n₀ ≤ L.length * 2 ^ (7 * L.length + 2) ∧ ProjEq (· ∈ L) (W σ₀ n₀) (W σ₀ T) := by
  obtain ⟨n₀, ⟨hle, hP⟩, hmin⟩ := exists_least_nat (fun n => n ≤ T ∧ ProjEq (· ∈ L) (W σ₀ n) (W σ₀ T))
    ⟨T, Nat.le_refl T, ProjEq.refl _ _⟩
  refine ⟨n₀, hle, ?_, hP⟩
  apply Classical.byContradiction
  intro hgt
  have hS : L.length * 2 ^ (7 * L.length + 2) < n₀ := Nat.lt_of_not_le hgt
  obtain ⟨a, b, hab, hbS, hPab⟩ := running_projection_repeats σ₀ L (fun k hk => hin k (by omega))
  have hrun := projEq_run (· ∈ L) (W σ₀ a) (W σ₀ b) hPab (n₀ - b) (fun k hk => by
    rw [← W_add]
    exact hin (a + k) (by omega))
  rw [← W_add, ← W_add, show b + (n₀ - b) = n₀ by omega] at hrun
  exact hmin (a + (n₀ - b)) (by omega) ⟨by omega, hrun.trans hP⟩

/-- **L8 for a block-aligned start.** The least time n₀ ≤ T_j with the projection of T_j (`least_projection_time`)
is T_j itself, which covers the zero return, or an earlier origin encounter with the same axis bit, hence a return
T_{j'} with j' ≡ j (mod 2). On the cells of L the complete projection agrees; outside them both symbol fields and
both visited sets, and the counters of every edge with no endpoint cell in L, are the defaults of
`before_departure`. -/
theorem bounded_representative_of (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).visited x = true ↔ x ∈ L) :
    ∃ j' : Nat, returnTime σ₀ hb.finiteRotorSupport j' < L.length * 2 ^ (7 * L.length + 2) + 1 ∧
      j' % 2 = j % 2 ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j')).symbols =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j')).visited =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, historyParity σ₀ hb j' p = historyParity σ₀ hb j p := by
  have hin : ∀ k, k < returnTime σ₀ hb.finiteRotorSupport j → (W σ₀ k).cell ∈ L :=
    fun k hk => (hL _).mp (occupied_visited σ₀ hk)
  obtain ⟨n₀, hle, hS, hP⟩ := least_projection_time σ₀ L _ hin
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hTpos : 0 < returnTime σ₀ hb.finiteRotorSupport j := by omega
    have h00 : (0, 0) ∈ L := (hL _).mp (origin_visited σ₀ hTpos)
    have hat : AtOrigin (W σ₀ n₀) :=
      ⟨hP.1.trans (atOrigin_W_returnTime σ₀ hb j).1, hP.2.1.trans (atOrigin_W_returnTime σ₀ hb j).2⟩
    have hbd0 := before_departure σ₀ n₀ (· ∈ L) (fun k hk => hin k (by omega))
    have hbdT := before_departure σ₀ _ (· ∈ L) hin
    obtain ⟨j', hj'⟩ := returns_complete σ₀ hb n₀ hat
    subst hj'
    refine ⟨j', by omega, ?_, ?_, ?_, ?_⟩
    · have hax := hP.2.2.2.2 axisEdge (Or.inl h00)
      rw [history_origin_label σ₀ hb j', history_origin_label σ₀ hb j] at hax
      exact hax
    · funext x
      by_cases hx : x ∈ L
      · exact hP.2.2.1 x hx
      · rw [(hbd0.1 x hx).2, (hbdT.1 x hx).2]
    · funext x
      by_cases hx : x ∈ L
      · exact hP.2.2.2.1 x hx
      · rw [(hbd0.1 x hx).1, (hbdT.1 x hx).1]
    · intro p
      apply Fin.ext
      show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j')).counters p % 2 =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).counters p % 2
      by_cases hp : p.cell ∈ L ∨ (cross p).cell ∈ L
      · exact hP.2.2.2.2 p hp
      · have hp1 : ¬ p.cell ∈ L := fun h => hp (Or.inl h)
        have hp2 : ¬ (cross p).cell ∈ L := fun h => hp (Or.inr h)
        rw [hbd0.2 p hp1 hp2, hbdT.2 p hp1 hp2]
  · refine ⟨j, by omega, rfl, rfl, rfl, fun _ => rfl⟩

/-- **L8 (Appendix C).** Every blank return has a representative return within S(|L|) with the same index parity,
the same full symbol field, the same full visited set and the same crossing parity at every half-edge. -/
theorem bounded_representative :
    ∀ (j : Nat) (L : List Cell),
      (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ L) →
      ∃ j' : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j' < L.length * 2 ^ (7 * L.length + 2) + 1 ∧
        j' % 2 = j % 2 ∧
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).symbols =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
        ∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p :=
  fun j L hL => bounded_representative_of blank blank_blockAligned j L hL

end TurmiteLean.Parity
