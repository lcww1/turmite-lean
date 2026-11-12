import TurmiteLean.Parity.CarrierCode

/-!
# Strict duration bounds for confined intervals of the actual walk (items 2 and 3)

Items 2 and 3 of the m6-confined-duration commission (`docs/m6_confined_duration_instruction_verbatim.md`).
Throughout, σ₀ is an arbitrary start field and the walk is the actual execution `W σ₀`. The only hypothesis on an
interval [a, b] is CONFINEMENT of the actual head to a finite list L of cells on the CLOSED interval,
`∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L`. No closed pose, endpoint rotor equality, block alignment, finite initial
support, visited-set equality or oddness is assumed. Write m = L.length.

* `outside_carrier_no_departure`: no departure from a cell outside L at the times a, …, a + k − 1 when a + k ≤ b
  (`departureCount_succ_of_ne`): the actual absence of departures.
* `outside_carrier_symbols_stable`: outside L every symbol keeps its value at time a throughout [a, b], from that
  absence of departures and VISITS (`W_symbols_interval`). The stability is derived: nothing about the field outside
  L is assumed.
* `carrierCode_eq_core_state`: equal codes (`carrierCode`, `CarrierCode.lean`) at two times of [a, b] give equal
  head cells, equal headings (the heading bit separates the two Arrival-compatible headings, Arrival from
  `arrival_W`) and equal FULL symbol fields: on L from the code, outside L from the derived stability.
* `confined_codes_distinct`: the codes at times a ≤ p < q ≤ b differ, by `core_state_no_repeat` (A0).
* `confined_carrier_length_pos`: m > 0, derived from confinement; `empty_carrier_not_confining`: the empty carrier
  confines no interval.
* `confined_interval_states_le`: the b − a + 1 states at the times a, …, b, both endpoint states included, have
  pairwise different codes below 2 * m * 4 ^ m, so b − a + 1 ≤ 2 * m * 4 ^ m (`bounded_pigeonhole`);
  `confined_interval_duration_lt`: the strict bound b − a < 2 * m * 4 ^ m; `confined_single_time`: the case a = b.

The general theorem holds for an arbitrary start field and counts the states at both endpoints. The hypothesis
`L.Nodup` belongs to the commissioned statements but is not used by the proof: a list with repetitions satisfies
the same inequality with its own, larger length, so duplicate-freeness only makes m the number of cells. No
finite-state cardinality, code injectivity or outside-field equality is a hypothesis. Nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **No departure outside the carrier**: under confinement, a cell outside `L` is left at none of the times
a, …, a + k − 1 (a + k ≤ b). -/
theorem outside_carrier_no_departure : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) →
    ∀ (x : Cell), x ∉ L → ∀ (k : Nat), a + k ≤ b → departureCount σ₀ a k x = 0 := by
  intro σ₀ a b L hconf x hx k
  induction k with
  | zero => intro _; exact departureCount_zero σ₀ a x
  | succ k ih =>
    intro hk
    have hne : (W σ₀ (a + k)).cell ≠ x := by
      intro he
      apply hx
      rw [← he]
      exact hconf (a + k) (by omega) (by omega)
    rw [departureCount_succ_of_ne σ₀ a k x hne]
    exact ih (by omega)

/-- **Outside-carrier stability, derived**: under confinement, a symbol outside `L` keeps its value at time a
throughout [a, b] (no departure, then VISITS). -/
theorem outside_carrier_symbols_stable : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) →
    ∀ (x : Cell), x ∉ L → ∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).symbols x = (W σ₀ a).symbols x := by
  intro σ₀ a b L hconf x hx n hn1 hn2
  have hz : departureCount σ₀ a (n - a) x = 0 :=
    outside_carrier_no_departure σ₀ a b L hconf x hx (n - a) (by omega)
  have v := W_symbols_interval σ₀ a (n - a) x
  change (W σ₀ (a + (n - a))).symbols x = (W σ₀ a).symbols x + increment (departureCount σ₀ a (n - a) x) at v
  rw [hz, add_increment_zero] at v
  have e : a + (n - a) = n := by omega
  rw [e] at v
  exact v

/-- **Equal codes give equal core states**: at two times of a confined interval, equal carrier codes give equal head
cells, equal headings (Arrival from the walk) and equal FULL symbol fields (outside `L` by the derived
stability). -/
theorem carrierCode_eq_core_state : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) →
    ∀ (p q : Nat), a ≤ p → p ≤ b → a ≤ q → q ≤ b → carrierCode L (W σ₀ p) = carrierCode L (W σ₀ q) →
      (W σ₀ p).cell = (W σ₀ q).cell ∧ (W σ₀ p).heading = (W σ₀ q).heading ∧
        (W σ₀ p).symbols = (W σ₀ q).symbols := by
  intro σ₀ a b L hconf p q hp1 hp2 hq1 hq2 he
  obtain ⟨hcell, hbit, hsym⟩ :=
    carrierCode_decode L (W σ₀ p) (W σ₀ q) (hconf p hp1 hp2) (hconf q hq1 hq2) he
  have harr : entryB (oddColour (W σ₀ p).cell) (W σ₀ p).heading.opposite = true := arrival_W σ₀ p
  have harr' : entryB (oddColour (W σ₀ q).cell) (W σ₀ q).heading.opposite = true := arrival_W σ₀ q
  rw [← hcell] at harr'
  have hhead : (W σ₀ p).heading = (W σ₀ q).heading :=
    arrivalHeadingBit_injective (oddColour (W σ₀ p).cell) (W σ₀ p).heading (W σ₀ q).heading harr harr' hbit
  refine ⟨hcell, hhead, ?_⟩
  funext x
  by_cases hx : x ∈ L
  · exact hsym x hx
  · rw [outside_carrier_symbols_stable σ₀ a b L hconf x hx p hp1 hp2,
      outside_carrier_symbols_stable σ₀ a b L hconf x hx q hq1 hq2]

/-- **Distinct codes**: at times a ≤ p < q ≤ b of a confined interval the carrier codes differ
(`core_state_no_repeat`). -/
theorem confined_codes_distinct : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) →
    ∀ (p q : Nat), a ≤ p → p < q → q ≤ b → carrierCode L (W σ₀ p) ≠ carrierCode L (W σ₀ q) := by
  intro σ₀ a b L hconf p q hp hpq hq he
  obtain ⟨hcell, hhead, hsym⟩ :=
    carrierCode_eq_core_state σ₀ a b L hconf p q hp (by omega) (by omega) hq he
  exact core_state_no_repeat σ₀ p q hpq hcell hhead hsym

/-- **m > 0, derived**: a carrier confining a nonempty interval is nonempty (the head at time a lies in it). -/
theorem confined_carrier_length_pos : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) →
    0 < L.length := by
  intro σ₀ a b L hab hconf
  exact List.length_pos_of_mem (hconf a (Nat.le_refl a) hab)

/-- **The empty carrier**, explicitly: it confines no interval a ≤ b. -/
theorem empty_carrier_not_confining : ∀ (σ₀ : SymbolField) (a b : Nat), a ≤ b →
    ¬ (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ ([] : List Cell)) := by
  intro σ₀ a b hab hconf
  exact absurd (hconf a (Nat.le_refl a) hab) List.not_mem_nil

/-- **The finite-carrier state count**: for an arbitrary start field, the b − a + 1 states at the times a, …, b
(both endpoints included) of an interval confined to `L` number at most 2 * m * 4 ^ m, m = L.length. The hypothesis
`L.Nodup` is carried but not used by the proof. -/
theorem confined_interval_states_le : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → L.Nodup →
    (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → b - a + 1 ≤ 2 * L.length * 4 ^ L.length := by
  intro σ₀ a b L hab _ hconf
  rcases Nat.lt_or_ge (b - a) (2 * L.length * 4 ^ L.length) with hlt | hge
  · omega
  · obtain ⟨p, q, hpq, hqN, heq⟩ := bounded_pigeonhole (2 * L.length * 4 ^ L.length)
      (fun k => carrierCode L (W σ₀ (a + k)))
      (fun k hk => carrierCode_lt L (W σ₀ (a + k)) (hconf (a + k) (by omega) (by omega)))
    exact absurd heq
      (confined_codes_distinct σ₀ a b L hconf (a + p) (a + q) (by omega) (by omega) (by omega))

/-- **The strict duration bound**: b − a < 2 * m * 4 ^ m for an interval confined to `L`. -/
theorem confined_interval_duration_lt : ∀ (σ₀ : SymbolField) (a b : Nat) (L : List Cell), a ≤ b → L.Nodup →
    (∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L) → b - a < 2 * L.length * 4 ^ L.length := by
  intro σ₀ a b L hab hnd hconf
  have h := confined_interval_states_le σ₀ a b L hab hnd hconf
  omega

/-- **The case a = b**, explicitly: one state, confined by the single membership of the head. -/
theorem confined_single_time : ∀ (σ₀ : SymbolField) (a : Nat) (L : List Cell), L.Nodup → (W σ₀ a).cell ∈ L →
    a - a + 1 ≤ 2 * L.length * 4 ^ L.length := by
  intro σ₀ a L hnd ha
  exact confined_interval_states_le σ₀ a a L (Nat.le_refl a) hnd (fun n h1 h2 => by
    have e : n = a := by omega
    rw [e]
    exact ha)

end TurmiteLean.Parity
