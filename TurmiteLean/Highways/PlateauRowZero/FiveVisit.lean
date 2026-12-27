import TurmiteLean.Highways.PlateauRowZero.GapEight

/-!
# The non-supporting side at `u`, and no row-zero first contact at gap eight

Under the common return-pair binders:

* `nonsupport_mate_south`, `nonsupport_history_zero`: the horizontal side of a row-zero mask cell with label
  difference zero is the south mate of the tile at `u`, and its counter is even at `u` (arc constancy with δ(N) = 1,
  then anchor D);
* `no_first_contact_gap_eight` (11): at `v = u + ρ + 8` there is no row-zero first contact
  (`row_first_contact_odd_gap`).

Targets 8, 9 and 10 (the five-visit timetable, uniqueness and the gap-seven characterisation) are not in this module.
No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Generic facts -/

theorem exists_first (P : Nat → Prop) :
    ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n with
  | zero =>
    intro ⟨k, hk, pk⟩
    have e : k = 0 := by omega
    rw [e] at pk
    exact ⟨0, Nat.le_refl _, pk, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro ⟨k, hk, pk⟩
    by_cases hp : ∃ k', k' ≤ n ∧ P k'
    · obtain ⟨m, hm, pm, hl⟩ := ih hp
      exact ⟨m, by omega, pm, hl⟩
    · exact ⟨k, hk, pk, fun k' hk' pk' => hp ⟨k', by omega, pk'⟩⟩

theorem sym_add_inc_zero : ∀ a : Symbol, a + increment 0 = a := by decide

theorem symbol_const (w : Nat) (x : Cell) :
    ∀ m, (∀ k, k < m → vis w k x = 0) → lapIter (w + m) Parity.blank x = lapIter w Parity.blank x := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hz
    rw [symbol_step w m x, hz m (by omega), ih (fun k hk => hz k (by omega))]
    exact sym_add_inc_zero _

/-- The single-step update with the parity law on Γ. -/
theorem step_parity (t : Nat) (p : LatticeHalfEdge) :
    countAt (t + 1) p = countAt t p ∨ (countAt (t + 1) p = countAt t p + 1 ∧ countAt t p % 2 = t % 2) := by
  have st := countAt_step t p
  have l := ind_le_one t 0 p
  rcases (show ind t 0 p = 0 ∨ ind t 0 p = 1 by omega) with e | e
  · left; omega
  · right
    have hg := (ind_one_iff t 0 _).mp e
    rw [Nat.add_zero] at hg
    have := countAt_mod_two_on_gamma t _ hg
    omega

theorem step_le (n : Nat → Nat) (hstep : ∀ t, n (t + 1) = n t ∨ (n (t + 1) = n t + 1 ∧ n t % 2 = t % 2))
    (t : Nat) : n t ≤ n (t + 1) ∧ n (t + 1) ≤ n t + 1 := by
  rcases hstep t with e | ⟨e, _⟩ <;> omega

/-! ## The non-supporting side at `u` -/

/-- The non-supporting horizontal side of a row-zero mask cell is the south mate of the tile at `u`. -/
theorem nonsupport_mate_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hx : returnMask u v (i, 0)) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (hd : labelDifference u v ⟨(i, 0), s⟩ = 0) :
    (tiling (lapIter u Parity.blank) (i, 0)).mate s = Side.south := by
  have adm := labelDifference_admissible u v hu hv h
  have one := mask_north_one u v hu hv h i hx
  have h0 : (0 : Parity).val = 0 := rfl
  have hN : labelDifference u v ⟨(i, 0), (tiling (lapIter u Parity.blank) (i, 0)).mate Side.north⟩ =
      labelDifference u v ⟨(i, 0), Side.north⟩ := adm.arc_constant ⟨(i, 0), Side.north⟩
  rcases tile_cases (tiling (lapIter u Parity.blank) (i, 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hN
    rcases hs with rfl | rfl
    · rw [hN] at hd
      have := congrArg Fin.val hd
      omega
    · exact h2
  · rw [h1] at hN
    rcases hs with rfl | rfl
    · exact h2
    · rw [hN] at hd
      have := congrArg Fin.val hd
      omega

/-- Its counter is even at `u`. -/
theorem nonsupport_history_zero (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hx : returnMask u v (i, 0)) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (hd : labelDifference u v ⟨(i, 0), s⟩ = 0) :
    countAt u ⟨(i, 0), s⟩ % 2 = 0 := by
  have hz := returnMask_visitCount_zero u v hu hv h _ hx
  have hng : ¬ OnGamma (lapIter u Parity.blank) ⟨(i, 0), s⟩ := by
    intro hg
    have := (gammaCell_iff _ _).mp ⟨s, hg⟩
    omega
  have m := nonsupport_mate_south u v hu hv h i hx s hs hd
  have e := anchorD_arc Parity.blank blank_blockAligned blank_reflInvariant u (i, 0) s hng
    (Or.inr (by rw [m]; exact onMirrorLine_axisHalfEdge i))
  have := congrArg Fin.val e
  rw [history_val] at this
  exact this

theorem exists_nonsupport (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hx : returnMask u v (i, 0)) :
    ∃ s : Side, (s = Side.east ∨ s = Side.west) ∧ labelDifference u v ⟨(i, 0), s⟩ = 0 := by
  rcases delta_split u v hu hv h i hx with ⟨_, b⟩ | ⟨a, _⟩
  · exact ⟨Side.west, Or.inr rfl, b⟩
  · exact ⟨Side.east, Or.inl rfl, a⟩

/-! ## Target 11 -/

/-- **At gap eight there is no row-zero first contact.** -/
theorem no_first_contact_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg8 : v = u + ρ + 8) :
    ∀ i : Int, ¬ SinglePass u v ρ (i, 0) := by
  intro i hs
  have := row_first_contact_odd_gap u v hu hv huv h ρ hρ i hs
  omega

end TurmiteLean.Highways.PlateauRowZero
