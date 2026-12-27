import TurmiteLean.Highways.PlateauRowZero.MirrorPairing
import TurmiteLean.Highways.PlateauEightLap.EightLap

/-!
# Omissions in a ten-lap window and triggers of the reflected loop

Two standalone facts about the laps of the actual blank LLRR history. No pair of returns, no equality of return data and
no parity of the initial lap is assumed anywhere in this file.

**Omissions.** A lap t uses a half-edge q when q is on Γ of the lap at t, and omits it otherwise.

* `successive_uses_odd`: two successive uses of a fixed half-edge are an odd number of laps apart.
* `ten_lap_two_omissions`: a half-edge of weight eight over the laps u, …, u + 9 is omitted on exactly two of them, at
  offsets a < b with b = a + 1 or (a, b) = (0, 9).
* `ten_lap_omission_distance`: any two omitted offsets a < b < 10 of such a half-edge satisfy b - a = 1 or b - a = 9.

**Loop triggers.** `WestLoopAt t` and `EastLoopAt t` say that the origin tile and the tile at (-1, 0), respectively
(1, 0), pair their common edge with their south sides; `NoRowNorth t` says that the lap at t uses no north side of row
zero, at any column.

* `west_loop_trigger`: let the lap at t use the east side of (-1, 0) but not its west side, with symbol 0 there. Then the
  west loop is present and all north sides of row zero are omitted, either at t or at t + 1.
* `east_loop_trigger`: the same at (1, 0), with the sides exchanged and the symbol 2.

**Route.** The cumulative counter of a half-edge rises by one at a use and is constant between uses, while at a use at t
it has the parity of t (`countAt_mod_two_on_gamma`); so successive uses have odd spacing. An omission whose two
neighbours in the window are uses would give uses two laps apart. For the triggers, the neighbour cell is visited once at
an even symbol, so its tile, which pairs the inward side with south, survives the lap. If the origin tile does not
already close the loop, then both its arcs are used, the south side being on Γ at every lap, and the double visit
switches it. In either case `reflected_loop_no_north` applies, by the reflection invariance of the blank history.

**Scope.** The triggers are implications for a single lap and its successor. Nothing is said about whether their
hypotheses, or a half-edge of weight eight, occur; nor about the separation of returns with equal data. No stage is
evaluated.
-/

namespace TurmiteLean.Highways.PlateauTenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero

/-! ## Definitions -/

/-- The lap at t uses no north side of row zero. -/
def NoRowNorth (t : Nat) : Prop :=
  ∀ i : Int, ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩

/-- At t the origin pairs south with west and (-1, 0) pairs east with south. -/
def WestLoopAt (t : Nat) : Prop :=
  (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west ∧
  (tiling (lapIter t Parity.blank) (-1,0)).mate Side.east = Side.south

/-- At t the origin pairs south with east and (1, 0) pairs west with south. -/
def EastLoopAt (t : Nat) : Prop :=
  (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east ∧
  (tiling (lapIter t Parity.blank) (1,0)).mate Side.west = Side.south

/-! ## Spacing of successive uses -/

/-- The counter is constant over a run of laps that omit the half-edge. -/
private theorem countAt_const (q : LatticeHalfEdge) (s : Nat) :
    ∀ n, (∀ r, s ≤ r → r < s + n → ¬ OnGamma (lapIter r Parity.blank) q) → countAt (s + n) q = countAt s q := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 := ih fun r hr hrn => h r hr (by omega)
    have h2 := countAt_step (s + n) q
    have h3 : ind (s + n) 0 q = 0 := (ind_zero_iff (s + n) 0 q).mpr (h (s + n) (by omega) (by omega))
    rw [← Nat.add_assoc]
    omega

/-- **Odd spacing.** Two successive uses of a fixed half-edge by the blank history are an odd number of laps apart. -/
theorem successive_uses_odd (q : LatticeHalfEdge) (s t : Nat) (hst : s < t)
    (hs : OnGamma (lapIter s Parity.blank) q) (ht : OnGamma (lapIter t Parity.blank) q)
    (hgap : ∀ r : Nat, s < r → r < t → ¬ OnGamma (lapIter r Parity.blank) q) :
    (t - s) % 2 = 1 := by
  have h1 := countAt_step s q
  have h2 : ind s 0 q = 1 := (ind_one_iff s 0 q).mpr hs
  have h3 := countAt_const q (s + 1) (t - (s + 1)) fun r hr hrt => hgap r (by omega) (by omega)
  rw [show s + 1 + (t - (s + 1)) = t by omega] at h3
  have h4 := countAt_mod_two_on_gamma s q hs
  have h5 := countAt_mod_two_on_gamma t q ht
  omega

/-! ## Two omissions in ten laps -/

private theorem indSum_add_one (u : Nat) (q : LatticeHalfEdge) (n : Nat) :
    indSum u q (n + 1) = indSum u q n + ind u n q := rfl

private theorem indSum_le (u : Nat) (q : LatticeHalfEdge) : ∀ n, indSum u q n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := indSum_add_one u q n
    have := ind_le_one u n q
    omega

/-- A deficit of zero: no lap of the window omits q. -/
private theorem no_omission (u : Nat) (q : LatticeHalfEdge) :
    ∀ n, indSum u q n = n → ∀ k, k < n → ind u k q ≠ 0 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    have h1 := indSum_add_one u q n
    have h2 := ind_le_one u n q
    have h3 := indSum_le u q n
    rcases (show k < n ∨ k = n by omega) with hk' | rfl
    · exact ih (by omega) k hk'
    · omega

/-- A deficit of one: exactly one lap of the window omits q. -/
private theorem one_omission (u : Nat) (q : LatticeHalfEdge) :
    ∀ n, indSum u q n + 1 = n → ∃ a, a < n ∧ ∀ k, k < n → (ind u k q = 0 ↔ k = a) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    have h1 := indSum_add_one u q n
    have h2 := ind_le_one u n q
    by_cases h0 : ind u n q = 0
    · refine ⟨n, by omega, fun k hk => ⟨fun hz => ?_, fun e => e ▸ h0⟩⟩
      apply Classical.byContradiction
      intro hne
      exact no_omission u q n (by omega) k (by omega) hz
    · obtain ⟨a, ha, hiff⟩ := ih (by omega)
      refine ⟨a, by omega, fun k hk => ?_⟩
      rcases (show k < n ∨ k = n by omega) with hk' | rfl
      · exact hiff k hk'
      · exact ⟨fun hz => absurd hz h0, fun e => by omega⟩

/-- A deficit of two: exactly two laps of the window omit q. -/
private theorem two_omissions (u : Nat) (q : LatticeHalfEdge) :
    ∀ n, indSum u q n + 2 = n →
      ∃ a b, a < b ∧ b < n ∧ ∀ k, k < n → (ind u k q = 0 ↔ k = a ∨ k = b) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    have h1 := indSum_add_one u q n
    have h2 := ind_le_one u n q
    by_cases h0 : ind u n q = 0
    · obtain ⟨a, ha, hiff⟩ := one_omission u q n (by omega)
      refine ⟨a, n, ha, by omega, fun k hk => ?_⟩
      rcases (show k < n ∨ k = n by omega) with hk' | rfl
      · have := hiff k hk'
        exact ⟨fun hz => Or.inl (this.mp hz), fun e => this.mpr (by omega)⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => h0⟩
    · obtain ⟨a, b, hab, hb, hiff⟩ := ih (by omega)
      refine ⟨a, b, hab, by omega, fun k hk => ?_⟩
      rcases (show k < n ∨ k = n by omega) with hk' | rfl
      · exact hiff k hk'
      · exact ⟨fun hz => absurd hz h0, fun e => by omega⟩

/-- An omission between two uses at the adjacent laps is impossible. -/
private theorem not_isolated (q : LatticeHalfEdge) (s : Nat)
    (h0 : OnGamma (lapIter s Parity.blank) q) (h1 : ¬ OnGamma (lapIter (s + 1) Parity.blank) q)
    (h2 : OnGamma (lapIter (s + 2) Parity.blank) q) : False := by
  have := successive_uses_odd q s (s + 2) (by omega) h0 h2 fun r hr hrt => by
    rw [show r = s + 1 by omega]; exact h1
  omega

/-- **Two omissions.** A half-edge of weight eight over the laps u, …, u + 9 is omitted on exactly two of them, which are
consecutive or the first and the last. -/
theorem ten_lap_two_omissions (u : Nat) (q : LatticeHalfEdge)
    (hw : edgeWeight u (u+10) q = 8) :
    ∃ a b : Nat, a < b ∧ b < 10 ∧ (b = a + 1 ∨ (a = 0 ∧ b = 9)) ∧
      ∀ k : Nat, k < 10 →
        (¬ OnGamma (lapIter (u+k) Parity.blank) q ↔ k = a ∨ k = b) := by
  rw [edgeWeight_eq u (u+10) (by omega), Nat.add_sub_cancel_left] at hw
  obtain ⟨a, b, hab, hb, hiff⟩ := two_omissions u q 10 (by omega)
  have key : ∀ k : Nat, k < 10 → (¬ OnGamma (lapIter (u+k) Parity.blank) q ↔ k = a ∨ k = b) :=
    fun k hk => (ind_zero_iff u k q).symm.trans (hiff k hk)
  have use : ∀ k : Nat, k < 10 → k ≠ a → k ≠ b → OnGamma (lapIter (u+k) Parity.blank) q := by
    intro k hk ha' hb'
    apply Classical.byContradiction
    intro hn
    rcases (key k hk).mp hn with e | e
    · exact ha' e
    · exact hb' e
  refine ⟨a, b, hab, hb, ?_, key⟩
  apply Classical.byContradiction
  intro hno
  by_cases ha : a = 0
  · -- b is isolated in the interior
    refine not_isolated q (u + (b - 1)) (use (b - 1) (by omega) (by omega) (by omega)) ?_ ?_
    · rw [show u + (b - 1) + 1 = u + b by omega]
      exact (key b hb).mpr (Or.inr rfl)
    · rw [show u + (b - 1) + 2 = u + (b + 1) by omega]
      exact use (b + 1) (by omega) (by omega) (by omega)
  · -- a is isolated in the interior
    refine not_isolated q (u + (a - 1)) (use (a - 1) (by omega) (by omega) (by omega)) ?_ ?_
    · rw [show u + (a - 1) + 1 = u + a by omega]
      exact (key a (by omega)).mpr (Or.inl rfl)
    · rw [show u + (a - 1) + 2 = u + (a + 1) by omega]
      exact use (a + 1) (by omega) (by omega) (by omega)

/-- **Distance of two omissions.** The form for a supplied ordered pair of omitted offsets. -/
theorem ten_lap_omission_distance (u : Nat) (q : LatticeHalfEdge)
    (hw : edgeWeight u (u+10) q = 8)
    (a b : Nat) (hab : a < b) (hb : b < 10)
    (ha0 : ¬ OnGamma (lapIter (u+a) Parity.blank) q)
    (hb0 : ¬ OnGamma (lapIter (u+b) Parity.blank) q) :
    b - a = 1 ∨ b - a = 9 := by
  obtain ⟨a', b', _, _, hd, hiff⟩ := ten_lap_two_omissions u q hw
  have h1 := (hiff a (by omega)).mp ha0
  have h2 := (hiff b hb).mp hb0
  omega

/-! ## Local moves at the origin and its neighbours -/

/-- A cell visited once at an even symbol keeps its tile. -/
private theorem tile_kept (t : Nat) (x : Cell) (h1 : visitCount (lapIter t Parity.blank) x = 1)
    (hp : parity (lapIter t Parity.blank x) = 0) :
    tiling (lapIter (t+1) Parity.blank) x = tiling (lapIter t Parity.blank) x := by
  rw [lapIter_succ']
  apply tiling_lap_of_not
  rw [exchanged_single_iff _ _ h1, hp]
  decide

/-- If a side of the origin not paired with south is used, both arcs of the origin are used and its tile is switched. -/
private theorem origin_switched (t : Nat) (s : Side) (hg : OnGamma (lapIter t Parity.blank) ⟨(0,0),s⟩)
    (hs : s ≠ Side.south) (hm : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south ≠ s) :
    tiling (lapIter (t+1) Parity.blank) (0,0) = (tiling (lapIter t Parity.blank) (0,0)).switch := by
  have h0 : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.south⟩ := onGamma_axis _
  have h1 := (onGamma_mate _ _ _).mpr h0
  have h2 := (onGamma_mate _ _ _).mpr hg
  rw [lapIter_succ']
  apply tiling_lap_of
  apply exchanged_of_double
  rw [visitCount_two_iff]
  intro r
  generalize tiling (lapIter t Parity.blank) (0,0) = T at hm h1 h2
  cases T <;> cases s <;> cases r <;>
    first
      | exact absurd rfl hs
      | exact absurd rfl hm
      | exact h0
      | exact hg
      | exact h1
      | exact h2

private theorem blank_lap_refl (t : Nat) : ReflInvariant (lapIter t Parity.blank) :=
  lapIter_reflect t _ blank_reflInvariant

private theorem west_no_north {t : Nat} (h : WestLoopAt t) : NoRowNorth t :=
  PlateauEightLap.reflected_loop_no_north _ (blank_lap_refl t) (Or.inl h)

private theorem east_no_north {t : Nat} (h : EastLoopAt t) : NoRowNorth t :=
  PlateauEightLap.reflected_loop_no_north _ (blank_lap_refl t) (Or.inr h)

private theorem switch_to_west : ∀ T : Tile, T.mate Side.south ≠ Side.west → T.switch.mate Side.south = Side.west := by
  intro T; cases T <;> decide

private theorem switch_to_east : ∀ T : Tile, T.mate Side.south ≠ Side.east → T.switch.mate Side.south = Side.east := by
  intro T; cases T <;> decide

/-! ## The triggers -/

/-- **West trigger.** Let the lap at t use the east side of (-1, 0) and not its west side, the symbol there being 0. Then
the loop through the origin and (-1, 0) is present at t or at t + 1, and at that same lap no north side of row zero is
used. -/
theorem west_loop_trigger (t : Nat)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩)
    (hout : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩)
    (hs : lapIter t Parity.blank (-1,0) = 0) :
    (WestLoopAt t ∧ NoRowNorth t) ∨ (WestLoopAt (t+1) ∧ NoRowNorth (t+1)) := by
  have hn : (tiling (lapIter t Parity.blank) (-1,0)).mate Side.east = Side.south := by
    rw [tiling_apply, hs]; decide
  by_cases h0 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west
  · exact Or.inl ⟨⟨h0, hn⟩, west_no_north ⟨h0, hn⟩⟩
  · have hv : visitCount (lapIter t Parity.blank) (-1,0) = 1 := by
      rw [← gammaIndicator_east_add_west, gammaIndicator_of _ _ hin, gammaIndicator_of_not _ _ hout]
    have hk := tile_kept t (-1,0) hv (by rw [hs]; decide)
    have ho : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ := (onGamma_cross _ ⟨(-1,0),Side.east⟩).mpr hin
    have hw := origin_switched t Side.west ho (by decide) h0
    have hl : WestLoopAt (t+1) := ⟨by rw [hw]; exact switch_to_west _ h0, by rw [hk]; exact hn⟩
    exact Or.inr ⟨hl, west_no_north hl⟩

/-- **East trigger.** Let the lap at t use the west side of (1, 0) and not its east side, the symbol there being 2. Then
the loop through the origin and (1, 0) is present at t or at t + 1, and at that same lap no north side of row zero is
used. -/
theorem east_loop_trigger (t : Nat)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩)
    (hout : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩)
    (hs : lapIter t Parity.blank (1,0) = 2) :
    (EastLoopAt t ∧ NoRowNorth t) ∨ (EastLoopAt (t+1) ∧ NoRowNorth (t+1)) := by
  have hn : (tiling (lapIter t Parity.blank) (1,0)).mate Side.west = Side.south := by
    rw [tiling_apply, hs]; decide
  by_cases h0 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east
  · exact Or.inl ⟨⟨h0, hn⟩, east_no_north ⟨h0, hn⟩⟩
  · have hv : visitCount (lapIter t Parity.blank) (1,0) = 1 := by
      rw [← gammaIndicator_east_add_west, gammaIndicator_of _ _ hin, gammaIndicator_of_not _ _ hout]
    have hk := tile_kept t (1,0) hv (by rw [hs]; decide)
    have ho : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ := (onGamma_cross _ ⟨(1,0),Side.west⟩).mpr hin
    have hw := origin_switched t Side.east ho (by decide) h0
    have hl : EastLoopAt (t+1) := ⟨by rw [hw]; exact switch_to_east _ h0, by rw [hk]; exact hn⟩
    exact Or.inr ⟨hl, east_no_north hl⟩

end TurmiteLean.Highways.PlateauTenLap
