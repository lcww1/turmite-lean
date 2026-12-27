import TurmiteLean.Highways.PlateauRowZero.FiveVisit

/-!
# The six-lap window of a five-visit row-zero mask cell

Under the common return-pair binders, write `r = u + ρ` and `g = v − r`. A five-visit row-zero mask cell `xᵢ = (i, 0)`
(`returnMask u v xᵢ ∧ visitTotal u v xᵢ = 5`) satisfies:

* `five_visit_gap_ge_seven` (8, lower bound): `7 ≤ g`;
* `five_visit_first_use`: under `v ≤ u + ρ + 8`, each horizontal side with label difference zero is on Γ of the lap at
  `v − 7`;
* `five_visit_timetable` (8): under `v ≤ u + ρ + 8`, such a side is on Γ of the lap at `t ∈ [u, v)` exactly when
  `t ∈ {v − 7, v − 6, v − 3, v − 2}`;
* `five_visit_unique` (9): under `v ≤ u + ρ + 8`, there is at most one such cell;
* `first_contact_iff_five_gap_seven` (10): under `v = u + ρ + 7`, a row-zero first contact is exactly a five-visit cell.

**Route.** `mask_once_even` gives `g ≥ 7`. Put `a = v − 7`. The cell is unvisited on `[u, a)` (`zero_below`, and at
`g = 8` also at `r` by `no_first_contact_gap_eight`), so its tile and its horizontal counters are those of `u`. Across
a non-supporting horizontal side `e` lies an even nonzero row-zero column whose west counter is `φ(N)` and east counter
`φ(N + 2)`, `φ(n) = 2 * (n / 4) + n % 4 / 3`, `N` its north counter (`even_col_data`). The counter of `e` is even at
`a`, rises by four up to `v` and cannot rise at the even lap `v − 1` (`step_parity`). Take `n = N` for the neighbour’s
west side and `n = N + 2` for its east side. Then `n(a) ≡ 2 (mod 4)` and `n` rises once on each lap of `[a, a + 6)`.
The four rises of `φ(n)` occur at offsets 0, 1, 4 and 5. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Arithmetic of `φ(n) = 2 * (n / 4) + n % 4 / 3` -/

/-- Four rises of `φ` in at most six unit steps force six steps from a value `≡ 2 (mod 4)`. -/
theorem phi_six (m n : Nat) (h1 : m ≤ n) (h2 : n ≤ m + 6)
    (h : 2 * (n / 4) + n % 4 / 3 = 2 * (m / 4) + m % 4 / 3 + 4) : n = m + 6 ∧ m % 4 = 2 := by
  omega

/-- From a value `≡ 2 (mod 4)`, `φ` rises at the offsets 0, 1, 4 and 5 among the first six. -/
theorem phi_step (m k : Nat) (hm : m % 4 = 2) (hk : k < 6) :
    (2 * ((m + k + 1) / 4) + (m + k + 1) % 4 / 3 = 2 * ((m + k) / 4) + (m + k) % 4 / 3 + 1 ↔
      (k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5)) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hh <;> omega

/-- The east counter of an even nonzero row-zero column is `φ(N + 2)`. -/
theorem phi_shift (N E W : Nat) (e : E + W = N) (w : W = 2 * (N / 4) + N % 4 / 3) :
    E = 2 * ((N + 2) / 4) + (N + 2) % 4 / 3 := by
  have : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases this with r | r | r | r <;> omega

/-- The six-lap window: a counter `φ ∘ n` with unit-step monotone `n` that rises by four over six laps rises exactly at
the offsets 0, 1, 4 and 5. -/
theorem window_steps (C n : Nat → Nat) (a : Nat)
    (hC : ∀ t, C t = 2 * (n t / 4) + n t % 4 / 3)
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → n t₁ ≤ n t₂)
    (hgrow : ∀ t₁ t₂, t₁ ≤ t₂ → n t₂ ≤ n t₁ + (t₂ - t₁))
    (h4 : C (a + 6) = C a + 4) :
    ∀ k, k < 6 → (C (a + k + 1) = C (a + k) + 1 ↔ (k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5)) := by
  intro k hk
  have e0 := hC a
  have e6 := hC (a + 6)
  have m6 := hmono a (a + 6) (by omega)
  have g6 := hgrow a (a + 6) (by omega)
  rw [show a + 6 - a = 6 by omega] at g6
  have p := phi_six (n a) (n (a + 6)) m6 g6 (by omega)
  have ga := hgrow a (a + k) (by omega)
  rw [show a + k - a = k by omega] at ga
  have gb := hgrow (a + k) (a + 6) (by omega)
  rw [show a + 6 - (a + k) = 6 - k by omega] at gb
  have nk : n (a + k) = n a + k := by omega
  have ga1 := hgrow a (a + k + 1) (by omega)
  rw [show a + k + 1 - a = k + 1 by omega] at ga1
  have gb1 := hgrow (a + k + 1) (a + 6) (by omega)
  rw [show a + 6 - (a + k + 1) = 5 - k by omega] at gb1
  have nk1 : n (a + k + 1) = n a + k + 1 := by omega
  rw [hC (a + k + 1), hC (a + k), nk, nk1]
  exact phi_step (n a) k p.2 hk

/-! ## Γ and the counter step -/

theorem gamma_iff_step (t : Nat) (p : LatticeHalfEdge) :
    OnGamma (lapIter t Parity.blank) p ↔ countAt (t + 1) p = countAt t p + 1 := by
  have st := countAt_step t p
  have l := ind_le_one t 0 p
  have i1 := ind_one_iff t 0 p
  rw [Nat.add_zero] at i1
  constructor
  · intro hg
    have := i1.mpr hg
    omega
  · intro he
    exact i1.mp (by omega)

/-- An unvisited stretch leaves the horizontal counters unchanged. -/
theorem quiet_count (u : Nat) (x : Cell) (m : Nat) (hz : ∀ k, k < m → vis u k x = 0) (s : Side)
    (hs : s = Side.east ∨ s = Side.west) : countAt (u + m) ⟨x, s⟩ = countAt u ⟨x, s⟩ := by
  have off := countAt_offset u ⟨x, s⟩ m
  have z : indSum u ⟨x, s⟩ m = 0 := by
    apply indSum_zero
    intro k hk
    have a := hz k hk
    have b := ind_ew u k x
    rcases hs with rfl | rfl <;> omega
  omega

/-! ## Target 8, lower bound -/

theorem five_visit_gap_ge_seven_core (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) :
    ∀ i : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 → 7 ≤ v - (u + ρ) := by
  intro i ⟨hx, h5⟩
  by_cases hle : v ≤ u + ρ + 6
  · have := (mask_once_even u v hu hv huv h ρ hρ hle i hx).1
    omega
  · omega

/-- **A five-visit row-zero mask cell has gap at least seven.** -/
theorem five_visit_gap_ge_seven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 → 7 ≤ v - (u + ρ) := by
  have _ := hg
  exact five_visit_gap_ge_seven_core u v hu hv huv h ρ hρ

/-! ## The quiet stretch `[u, v − 7)` -/

theorem five_visit_quiet (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5) :
    u + ρ ≤ v - 7 ∧ ∀ k, k < v - 7 - u → vis u k (i, 0) = 0 := by
  have g7 := five_visit_gap_ge_seven_core u v hu hv huv h ρ hρ i hX
  obtain ⟨hx, _⟩ := hX
  refine ⟨by omega, ?_⟩
  intro k hk
  rcases (show k < ρ ∨ k = ρ by omega) with hk' | hk'
  · exact zero_below u v ρ hu hv h hρ k hk' _ hx
  · rw [hk']
    have g8 : v = u + ρ + 8 := by omega
    have nf := no_first_contact_gap_eight u v hu hv huv h ρ hρ g8 i
    have mp := mask_positive_iff_singlePass u v ρ hu hv h hρ (i, 0)
    show visitCount (lapIter (u + ρ) Parity.blank) (i, 0) = 0
    exact Classical.byContradiction (fun hne => nf (mp.mp ⟨hx, by omega⟩))

/-! ## The window of a non-supporting side -/

theorem five_visit_core (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5)
    (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i, 0), s⟩ = 0) :
    countAt v ⟨(i, 0), s⟩ = countAt (v - 1) ⟨(i, 0), s⟩ ∧
    ∀ k, k < 6 → (countAt (v - 7 + k + 1) ⟨(i, 0), s⟩ = countAt (v - 7 + k) ⟨(i, 0), s⟩ + 1 ↔
      (k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5)) := by
  obtain ⟨hq, hz⟩ := five_visit_quiet u v hu hv huv h ρ hρ hg i hX
  obtain ⟨hx, h5⟩ := hX
  obtain ⟨_, _, im1⟩ := mask_ne u v hu hv h i hx
  obtain ⟨ho, -⟩ := five_visit_neighbour u v hu hv huv h ρ hρ hg i ⟨hx, h5⟩
  obtain ⟨-, red⟩ := odd_mask_reduction_eight u v hu hv huv h ρ hρ hg i hx ho
  obtain ⟨hv5, -⟩ := red s hs hd
  have ev := nonsupport_history_zero u v hu hv h i hx s hs hd
  have qa := quiet_count u (i, 0) (v - 7 - u) hz s hs
  rw [show u + (v - 7 - u) = v - 7 by omega] at qa
  have add := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i, 0), s⟩
  have sp := step_parity (v - 1) ⟨(i, 0), s⟩
  rw [show v - 1 + 1 = v by omega] at sp
  have last : countAt v ⟨(i, 0), s⟩ = countAt (v - 1) ⟨(i, 0), s⟩ := by
    rcases sp with e | ⟨e, p⟩
    · exact e
    · exfalso
      have : (v - 1) % 2 = 0 := by omega
      omega
  refine ⟨last, ?_⟩
  have h4 : countAt (v - 7 + 6) ⟨(i, 0), s⟩ = countAt (v - 7) ⟨(i, 0), s⟩ + 4 := by
    rw [show v - 7 + 6 = v - 1 by omega]
    omega
  rcases hs with rfl | rfl
  · exact window_steps (fun t => countAt t ⟨(i, 0), Side.east⟩) (fun t => countAt t ⟨(i + 1, 0), Side.north⟩)
      (v - 7)
      (fun t => by
        have e := countAt_east_eq_west t i
        have d := (even_col_data t (i + 1) (by omega) (by omega)).2
        omega)
      (fun _ _ h12 => countAt_mono h12 _)
      (fun _ _ h12 => countAt_growth _ h12)
      h4
  · exact window_steps (fun t => countAt t ⟨(i, 0), Side.west⟩) (fun t => countAt t ⟨(i - 1, 0), Side.north⟩ + 2)
      (v - 7)
      (fun t => by
        have e := countAt_east_eq_west t (i - 1)
        rw [show i - 1 + 1 = i by omega] at e
        obtain ⟨d1, d2⟩ := even_col_data t (i - 1) (by omega) (by omega)
        have := phi_shift _ _ _ d1 d2
        omega)
      (fun _ _ h12 => by have := countAt_mono h12 ⟨(i - 1, 0), Side.north⟩; omega)
      (fun _ _ h12 => by have := countAt_growth ⟨(i - 1, 0), Side.north⟩ h12; omega)
      h4

/-! ## The first use -/

/-- **Each non-supporting horizontal side of a five-visit cell is on Γ of the lap at `v − 7`.** -/
theorem five_visit_first_use (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 →
      ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 0 →
        OnGamma (lapIter (v - 7) Parity.blank) ⟨(i, 0), s⟩ := by
  intro i hX s hs hd
  obtain ⟨-, core⟩ := five_visit_core u v hu hv huv h ρ hρ hg i hX s hs hd
  have c := (core 0 (by omega)).mpr (Or.inl rfl)
  rw [Nat.add_zero] at c
  exact (gamma_iff_step (v - 7) _).mpr c

/-! ## Target 9 -/

/-- A five-visit cell crosses the axis at its own column on the lap at `v − 7`. -/
theorem five_visit_axis (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5) :
    OnGamma (lapIter (v - 7) Parity.blank) (axisHalfEdge i) := by
  obtain ⟨s, hs, hd⟩ := exists_nonsupport u v hu hv h i hX.1
  have fu := five_visit_first_use u v hu hv huv h ρ hρ hg i hX s hs hd
  obtain ⟨hq, hz⟩ := five_visit_quiet u v hu hv huv h ρ hρ hg i hX
  have tile := symbol_const u (i, 0) (v - 7 - u) hz
  rw [show u + (v - 7 - u) = v - 7 by omega] at tile
  have m := nonsupport_mate_south u v hu hv h i hX.1 s hs hd
  have tt : tiling (lapIter (v - 7) Parity.blank) (i, 0) = tiling (lapIter u Parity.blank) (i, 0) := by
    unfold tiling rotorConfiguration
    simp only [tile]
  have e := (onGamma_mate (lapIter (v - 7) Parity.blank) (i, 0) s).mpr fu
  rw [tt, m] at e
  exact e

/-- **At most one five-visit row-zero mask cell.** -/
theorem five_visit_unique (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i j : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 →
      returnMask u v (j, 0) ∧ visitTotal u v (j, 0) = 5 → i = j := by
  intro i j hi hj
  have ai := five_visit_axis u v hu hv huv h ρ hρ hg i hi
  have aj := five_visit_axis u v hu hv huv h ρ hρ hg j hj
  obtain ⟨c, _, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant (v - 7)
  have i0 := (mask_ne u v hu hv h i hi.1).1
  have j0 := (mask_ne u v hu hv h j hj.1).1
  rcases (hc i).mp ai with e | e
  · exact absurd e i0
  · rcases (hc j).mp aj with e' | e'
    · exact absurd e' j0
    · rw [e, e']

/-! ## Target 10 -/

theorem ind_le_edgeWeight (u v k : Nat) (hk : u + k < v) (p : LatticeHalfEdge) : ind u k p ≤ edgeWeight u v p := by
  have st := countAt_step (u + k) p
  have sh := ind_shift u k 0 p
  rw [Nat.add_zero] at sh
  have m1 := countAt_mono (show u ≤ u + k by omega) p
  have m2 := countAt_mono (show u + k + 1 ≤ v by omega) p
  unfold edgeWeight
  omega

/-- **At gap seven a row-zero first contact is exactly a five-visit row-zero mask cell.** -/
theorem first_contact_iff_five_gap_seven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg7 : v = u + ρ + 7) :
    ∀ i : Int, SinglePass u v ρ (i, 0) ↔ (returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5) := by
  intro i
  have hg : v ≤ u + ρ + 8 := by omega
  constructor
  · intro hF
    obtain ⟨hx, h1⟩ := hF
    have hv1 : vis u ρ (i, 0) = 1 := h1
    have hN := north_off_at_rho u v hu hv h ρ hρ i hx
    have ns := ind_ns u ρ (i, 0)
    have ew := ind_ew u ρ (i, 0)
    have hS : ind u ρ ⟨(i, 0), Side.south⟩ = 1 := by omega
    have hodd : i % 2 = 1 := by
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with e | e
      · exfalso
        obtain ⟨-, -, wS, -⟩ := even_mask_rigidity_eight u v hu hv huv h ρ hρ hg i hx e
        have := ind_le_edgeWeight u v ρ (by omega) ⟨(i, 0), Side.south⟩
        omega
      · exact e
    obtain ⟨s, hs, hsg⟩ : ∃ s : Side, (s = Side.east ∨ s = Side.west) ∧ ind u ρ ⟨(i, 0), s⟩ = 1 := by
      have le1 := ind_le_one u ρ ⟨(i, 0), Side.east⟩
      rcases (show ind u ρ ⟨(i, 0), Side.east⟩ = 1 ∨ ind u ρ ⟨(i, 0), Side.west⟩ = 1 by omega) with e | e
      · exact ⟨Side.east, Or.inl rfl, e⟩
      · exact ⟨Side.west, Or.inr rfl, e⟩
    have hgam := (ind_one_iff u ρ _).mp hsg
    have hd := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) _ hgam
    have wpos := ind_le_edgeWeight u v ρ (by omega) ⟨(i, 0), s⟩
    obtain ⟨-, red⟩ := odd_mask_reduction_eight u v hu hv huv h ρ hρ hg i hx hodd
    obtain ⟨hv5, h04⟩ := red s hs hd
    refine ⟨hx, ?_⟩
    omega
  · intro hX
    obtain ⟨s, hs, hd⟩ := exists_nonsupport u v hu hv h i hX.1
    have fu := five_visit_first_use u v hu hv huv h ρ hρ hg i hX s hs hd
    rw [show v - 7 = u + ρ by omega] at fu
    have pos : 0 < visitCount (lapIter (u + ρ) Parity.blank) (i, 0) := (gammaCell_iff _ _).mp ⟨s, fu⟩
    exact (mask_positive_iff_singlePass u v ρ hu hv h hρ (i, 0)).mp ⟨hX.1, pos⟩

/-! ## Target 8, the timetable -/

/-- **The timetable of a non-supporting side of a five-visit cell over `[u, v)`.** -/
theorem five_visit_timetable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 →
      ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 0 →
        ∀ t : Nat, u ≤ t → t < v →
          (OnGamma (lapIter t Parity.blank) ⟨(i, 0), s⟩ ↔ (t + 7 = v ∨ t + 6 = v ∨ t + 3 = v ∨ t + 2 = v)) := by
  intro i hX s hs hd t hut htv
  obtain ⟨hq, hz⟩ := five_visit_quiet u v hu hv huv h ρ hρ hg i hX
  obtain ⟨last, core⟩ := five_visit_core u v hu hv huv h ρ hρ hg i hX s hs hd
  rw [gamma_iff_step]
  rcases (show t < v - 7 ∨ (v - 7 ≤ t ∧ t < v - 1) ∨ t = v - 1 by omega) with h1 | ⟨h1, h2⟩ | h1
  · have z : visitCount (lapIter (u + (t - u)) Parity.blank) (i, 0) = 0 := hz (t - u) (by omega)
    rw [show u + (t - u) = t by omega] at z
    have z' : vis t 0 (i, 0) = 0 := z
    have ew := ind_ew t 0 (i, 0)
    have st := countAt_step t ⟨(i, 0), s⟩
    have hi0 : ind t 0 ⟨(i, 0), s⟩ = 0 := by rcases hs with rfl | rfl <;> omega
    constructor
    · intro e; omega
    · intro e; omega
  · have c := core (t - (v - 7)) (by omega)
    rw [show v - 7 + (t - (v - 7)) = t by omega] at c
    rw [c]
    constructor
    · intro e; omega
    · intro e; omega
  · rw [h1, show v - 1 + 1 = v by omega, last]
    constructor
    · intro e; omega
    · intro e; omega

end TurmiteLean.Highways.PlateauRowZero
