import TurmiteLean.Highways.PlateauTwelveLap.CyclicPairs
import TurmiteLean.Highways.PlateauTenLap.TenLap

/-!
# No isolated omission, and separation twelve

Statements about two odd returns `u < v` of the blank LLRR history with equal return data.

**Conventions.** The window `[u, v)` is measured between the two odd returns, not from a first contact. Its laps are the `t`
with `u ≤ t < v`; symbols, tiles, loops and curves are read before the lap in question. A lap omits a half-edge if the
distinguished curve of that lap does not contain it. The cyclic predecessor of `u` is `v - 1` and the cyclic successor of
`v - 1` is `u`. For `v = u + 12` slots are offsets `k < 12`, with neighbours `(k+11) % 12` and `(k+1) % 12`. `WestLoopAt` and
`EastLoopAt` are the two loops around the south corners of the origin.

* `no_isolated_row_north_omission`: for every separation, every column and every lap of the window, an omitted north side of
  row zero is omitted on the cyclic predecessor or on the cyclic successor as well.
* `twelve_lap_north_le_six`: if `v = u + 12`, every north side of row zero has weight at most 6.
* `twelve_lap_exclusion`: hence `v ≠ u + 12`.
* `gap_fourteen`: with the earlier bound `u + 12 ≤ v` and parity, `u + 14 ≤ v`.

**Argument.** *Omissions.* If `t > u` is an isolated omission, the uses at `t - 1` and `t + 1` are successive and two laps
apart, but successive uses have odd distance. For `t = v - 1` the use at `u` is read at `v`, whose tiling is that of `u`;
this is the only place where the lap `v` occurs. If `t = u`, a cell of the return mask is not visited at `u + 1`. Off the
mask the counter of the north side has the same parity at `u` and at `v`. Uses at the even laps `u + 1` and `v - 1` have even
counters before them, so the counter is even at `u`, where nothing is added, and odd at `v`. The history is never assumed to
be periodic.

*Weight bound.* Fix a column. Some neighbour of the origin has two cyclic pairs of south uses, each with the loop `L` of its
side on both slots or on one isolated slot. A loop of either orientation omits every north side of row zero. So each pair
gives two slots that omit the fixed side and do not carry the opposite loop `M`: both slots of the pair, or the isolated slot
and one of its neighbours, by the first theorem. The four slots are distinct, since the neighbourhoods of the pairs are
disjoint. At least two further slots carry `M`, and they omit the side too. This leaves at most `12 - 4 - 2 = 6` uses. Both
choices of `L` are treated, without any symmetry of the history.

*Exclusion.* At separation twelve some column has north weight 7 or 8, which contradicts the bound at that column.

**Scope.** Necessary conditions on a pair of odd returns with equal data. It is not shown that such a pair exists or that the
bound 14 is attained, and nothing is said about the growth of the plateaus. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauSeparation

/-! ## Omissions of a north side of row zero -/

/-- A half-edge used at `u` is used at `v`: the two tilings are equal. -/
private theorem use_at_end {u v : Nat} (h : BlankReturnDataEq u v) {q : LatticeHalfEdge}
    (hq : OnGamma (lapIter u Parity.blank) q) : OnGamma (lapIter v Parity.blank) q := by
  have e : tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
    funext x
    rw [tiling_apply, tiling_apply, h.2.1 x]
  rw [onGamma_eq_of_tiling e]
  exact hq

/-- Off the return mask the counter of the north side has the same parity at both returns. -/
private theorem north_parity (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hx : ¬ returnMask u v (i,0)) :
    countAt u ⟨(i,0),Side.north⟩ % 2 = countAt v ⟨(i,0),Side.north⟩ % 2 := by
  obtain ⟨hE, hW⟩ := off_mask_delta u v hu hv h i hx
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h i
  have d := delta_val u v ⟨(i,0),Side.north⟩
  rw [hE, hW] at e2
  have h0 : (0 : Parity).val = 0 := rfl
  omega

/-- Uses at `t - 1` and `t + 1` exclude an omission at `t`. -/
private theorem no_gap_two (q : LatticeHalfEdge) (t : Nat) (ht : 0 < t)
    (hm : ¬ OnGamma (lapIter t Parity.blank) q)
    (h1 : OnGamma (lapIter (t-1) Parity.blank) q) (h2 : OnGamma (lapIter (t+1) Parity.blank) q) : False := by
  have := successive_uses_odd q (t-1) (t+1) (by omega) h1 h2 fun r hr hr' => by
    have e : r = t := by omega
    rw [e]
    exact hm
  omega

/-- An omission at `u` is accompanied by one at `v - 1` or at `u + 1`. -/
private theorem first_lap_omission (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (i : Int)
    (hm : ¬ OnGamma (lapIter u Parity.blank) ⟨(i,0),Side.north⟩)
    (h1 : OnGamma (lapIter (v-1) Parity.blank) ⟨(i,0),Side.north⟩)
    (h2 : OnGamma (lapIter (u+1) Parity.blank) ⟨(i,0),Side.north⟩) : False := by
  by_cases hx : returnMask u v (i,0)
  · exact (visitCount_zero_iff _ _).mp (returnMask_visitCount_one_zero u v hu hv h _ hx) _ h2
  · have p := north_parity u v hu hv h i hx
    have c1 := countAt_mod_two_on_gamma (v-1) _ h1
    have c2 := countAt_mod_two_on_gamma (u+1) _ h2
    have s1 := countAt_step (v-1) ⟨(i,0),Side.north⟩
    have s2 := countAt_step u ⟨(i,0),Side.north⟩
    have i1 : ind (v-1) 0 ⟨(i,0),Side.north⟩ = 1 := (ind_one_iff (v-1) 0 _).mpr h1
    have i2 : ind u 0 ⟨(i,0),Side.north⟩ = 0 := (ind_zero_iff u 0 _).mpr hm
    rw [show v - 1 + 1 = v by omega] at s1
    omega

/-- **No isolated omission.** For two odd returns with equal data, at any separation, a north side of row zero that is
omitted on a lap of `[u, v)` is omitted on the cyclic predecessor or on the cyclic successor of that lap. -/
theorem no_isolated_row_north_omission (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (t : Nat) (hut : u ≤ t) (htv : t < v)
    (hm : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) :
    (¬ OnGamma (lapIter (if t = u then v - 1 else t - 1) Parity.blank) ⟨(i,0),Side.north⟩) ∨
    (¬ OnGamma (lapIter (if t + 1 = v then u else t + 1) Parity.blank) ⟨(i,0),Side.north⟩) := by
  have _ := htv
  apply Classical.byContradiction
  intro hno
  have h1 := Classical.byContradiction fun g => hno (Or.inl g)
  have h2 := Classical.byContradiction fun g => hno (Or.inr g)
  by_cases e : t = u
  · subst e
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right (by omega)] at h2
    exact first_lap_omission t v hu hv h i hm h1 h2
  · rw [ite_eq_right e] at h1
    by_cases e' : t + 1 = v
    · rw [ite_eq_left e'] at h2
      have h3 := use_at_end h h2
      rw [← e'] at h3
      exact no_gap_two _ t (by omega) hm h1 h3
    · rw [ite_eq_right e'] at h2
      exact no_gap_two _ t (by omega) hm h1 h2

/-! ## Loops -/

private theorem loop_omits (t : Nat) (hl : WestLoopAt t ∨ EastLoopAt t) (i : Int) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ :=
  reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) hl i

private theorem loops_exclusive (t : Nat) (hw : WestLoopAt t) (he : EastLoopAt t) : False :=
  absurd (hw.1.symm.trans he.1) (by decide)

/-! ## Two slots for each cyclic pair -/

/-- The slot `k` omits the north side of `(i, 0)` and does not carry the loop `M`. -/
private def Spare (u : Nat) (i : Int) (M : Nat → Prop) (k : Nat) : Prop :=
  ¬ OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩ ∧ ¬ M (u+k)

/-- The first theorem in offsets, for `v = u + 12`. -/
private theorem slot_omission (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) (i : Int) (k : Nat) (hk : k < 12)
    (hm : ¬ OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩) :
    ¬ OnGamma (lapIter (u + (k+11) % 12) Parity.blank) ⟨(i,0),Side.north⟩ ∨
    ¬ OnGamma (lapIter (u + (k+1) % 12) Parity.blank) ⟨(i,0),Side.north⟩ := by
  have key := no_isolated_row_north_omission u v hu hv huv h i (u+k) (by omega) (by omega) hm
  have e1 : (if u + k = u then v - 1 else u + k - 1) = u + (k+11) % 12 := by split <;> omega
  have e2 : (if u + k + 1 = v then u else u + k + 1) = u + (k+1) % 12 := by split <;> omega
  rw [e1, e2] at key
  exact key

/-- Each pair has two different spare slots among the four from one before to two after its start. -/
private theorem pair_spares (u : Nat) (i : Int) (L M : Nat → Prop)
    (om : ∀ k, k < 12 → ¬ OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩ →
      ¬ OnGamma (lapIter (u + (k+11) % 12) Parity.blank) ⟨(i,0),Side.north⟩ ∨
      ¬ OnGamma (lapIter (u + (k+1) % 12) Parity.blank) ⟨(i,0),Side.north⟩)
    (hL : ∀ k, L (u+k) → Spare u i M k) (hM : ∀ t, M t → WestLoopAt t ∨ EastLoopAt t)
    (c : Nat) (hc : c < 12) (hp : TwelveLoopPair u L c) :
    ∃ r s : Nat, r < 4 ∧ s < 4 ∧ (c+11+r) % 12 ≠ (c+11+s) % 12 ∧
      Spare u i M ((c+11+r) % 12) ∧ Spare u i M ((c+11+s) % 12) := by
  -- An isolated slot of the loop `L` and one of its neighbours.
  have iso : ∀ k, k < 12 → L (u+k) → TwelveLoopIsolated u k →
      Spare u i M ((k+11) % 12) ∨ Spare u i M ((k+1) % 12) := by
    intro k hk hl hi
    rcases om k hk (hL k hl).1 with g | g
    · exact Or.inl ⟨g, fun m => hi.1 (hM _ m)⟩
    · exact Or.inr ⟨g, fun m => hi.2 (hM _ m)⟩
  have e1 : (c+11+1) % 12 = c := by omega
  have e2 : (c+11+2) % 12 = (c+1) % 12 := by omega
  have e0 : ((c+1) % 12 + 11) % 12 = (c+11+1) % 12 := by omega
  have e3 : ((c+1) % 12 + 1) % 12 = (c+11+3) % 12 := by omega
  rcases hp with ⟨l0, l1⟩ | ⟨l0, -, hi⟩ | ⟨-, l1, hi⟩
  · exact ⟨1, 2, by decide, by decide, by omega, e1.symm ▸ hL c l0, e2.symm ▸ hL _ l1⟩
  · rcases iso c hc l0 hi with g | g
    · exact ⟨1, 0, by decide, by decide, by omega, e1.symm ▸ hL c l0, g⟩
    · exact ⟨1, 2, by decide, by decide, by omega, e1.symm ▸ hL c l0, e2.symm ▸ g⟩
  · rcases iso _ (Nat.mod_lt _ (by decide)) l1 hi with g | g
    · exact ⟨2, 1, by decide, by decide, by omega, e2.symm ▸ hL _ l1, e0 ▸ g⟩
    · exact ⟨2, 3, by decide, by decide, by omega, e2.symm ▸ hL _ l1, e3 ▸ g⟩

/-! ## The count -/

open Classical in
/-- The contribution of the slot `k` to the tally of `P`. -/
private noncomputable def slot (u : Nat) (P : Nat → Prop) (k : Nat) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u P n := rfl

private theorem indSum_succ (u : Nat) (p : LatticeHalfEdge) (n : Nat) :
    indSum u p (n+1) = indSum u p n + ind u n p := rfl

private theorem slot_le_one (u : Nat) (P : Nat → Prop) (k : Nat) : slot u P k ≤ 1 := by
  unfold slot
  split <;> decide

private theorem slot_zero {u k : Nat} {P : Nat → Prop} (h : ¬ P (u+k)) : slot u P k = 0 := ite_eq_right h

/-- One if the slot `k` lies in the prefix of length `n`. -/
private def flag (k n : Nat) : Nat := if k < n then 1 else 0

private theorem flag_zero (k : Nat) : flag k 0 = 0 := ite_eq_right (Nat.not_lt_zero k)

private theorem flag_self (n : Nat) : flag n (n+1) = flag n n + 1 := by
  unfold flag
  rw [ite_eq_left (Nat.lt_succ_self n), ite_eq_right (Nat.lt_irrefl n)]

private theorem flag_other {k n : Nat} (h : n ≠ k) : flag k (n+1) = flag k n := by
  unfold flag
  by_cases g : k < n
  · rw [ite_eq_left g, ite_eq_left (by omega)]
  · rw [ite_eq_right g, ite_eq_right (by omega)]

private theorem flag_one {k n : Nat} (h : k < n) : flag k n = 1 := ite_eq_left h

/-- Uses of the side, loops `M` and four different spare slots are counted on different slots of every prefix. -/
private theorem prefix_count (u : Nat) (i : Int) (M : Nat → Prop)
    (hM : ∀ k, M (u+k) → ¬ OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.north⟩)
    (a b c d : Nat) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (sa : Spare u i M a) (sb : Spare u i M b) (sc : Spare u i M c) (sd : Spare u i M d) :
    ∀ n, indSum u ⟨(i,0),Side.north⟩ n + lapTally u M n + flag a n + flag b n + flag c n + flag d n ≤ n := by
  have one : ∀ k, ind u k ⟨(i,0),Side.north⟩ + slot u M k ≤ 1 := by
    intro k
    by_cases m : M (u+k)
    · have := (ind_zero_iff u k _).mpr (hM k m)
      have := slot_le_one u M k
      omega
    · have := slot_zero m
      have := ind_le_one u k ⟨(i,0),Side.north⟩
      omega
  have none : ∀ k, Spare u i M k → ind u k ⟨(i,0),Side.north⟩ + slot u M k = 0 := by
    intro k hk
    have := (ind_zero_iff u k _).mpr hk.1
    have := slot_zero hk.2
    omega
  intro n
  induction n with
  | zero =>
    rw [flag_zero, flag_zero, flag_zero, flag_zero]
    exact Nat.le_refl 0
  | succ n ih =>
    rw [indSum_succ, tally_succ]
    by_cases ea : n = a
    · subst ea
      have := none _ sa
      rw [flag_self, flag_other hab, flag_other hac, flag_other had]
      omega
    by_cases eb : n = b
    · subst eb
      have := none _ sb
      rw [flag_self, flag_other ea, flag_other hbc, flag_other hbd]
      omega
    by_cases ec : n = c
    · subst ec
      have := none _ sc
      rw [flag_self, flag_other ea, flag_other eb, flag_other hcd]
      omega
    by_cases ed : n = d
    · subst ed
      have := none _ sd
      rw [flag_self, flag_other ea, flag_other eb, flag_other ec]
      omega
    have := one n
    rw [flag_other ea, flag_other eb, flag_other ec, flag_other ed]
    omega

/-! ## Separation twelve -/

/-- **North weights.** At separation twelve every north side of row zero is used on at most six laps of the window. -/
theorem twelve_lap_north_le_six (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 6 := by
  obtain ⟨y, L, a, b, hz, hp, -, pa, pb⟩ := twelve_lap_cyclic_pairs u v hu hv huv h12 h
  obtain ⟨tw, te, -⟩ := twelve_lap_loop_bounds u v hu hv huv h12 h
  -- `M` is the loop on the other side of the origin.
  have other : ∃ M : Nat → Prop, 2 ≤ lapTally u M (v-u) ∧ (∀ t, M t → WestLoopAt t ∨ EastLoopAt t) ∧
      ∀ t, L t → (WestLoopAt t ∨ EastLoopAt t) ∧ ¬ M t := by
    rcases hz with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨EastLoopAt, te, fun _ => Or.inr, fun t l => ⟨Or.inl l, loops_exclusive t l⟩⟩
    · exact ⟨WestLoopAt, tw, fun _ => Or.inl, fun t l => ⟨Or.inr l, fun m => loops_exclusive t m l⟩⟩
  obtain ⟨M, hM2, hM, hLM⟩ := other
  have om := slot_omission u v hu hv huv h12 h i
  have hL : ∀ k, L (u+k) → Spare u i M k := fun k l => ⟨loop_omits _ (hLM _ l).1 i, (hLM _ l).2⟩
  have hb : b < 12 := hp.2.1
  have ha : a < 12 := Nat.lt_trans hp.1 hb
  obtain ⟨r1, s1, hr1, hs1, n1, x1, y1⟩ := pair_spares u i L M om hL hM a ha pa
  obtain ⟨r2, s2, hr2, hs2, n2, x2, y2⟩ := pair_spares u i L M om hL hM b hb pb
  have dis := twelve_pair_neighbourhoods_disjoint u y a b hp
  have count := prefix_count u i M (fun k m => loop_omits _ (hM _ m) i) _ _ _ _
    n1 (dis r1 r2 hr1 hr2) (dis r1 s2 hr1 hs2) (dis s1 r2 hs1 hr2) (dis s1 s2 hs1 hs2) n2 x1 y1 x2 y2 12
  have lt : ∀ m, m % 12 < 12 := fun m => Nat.mod_lt m (by decide)
  rw [flag_one (lt _), flag_one (lt _), flag_one (lt _), flag_one (lt _)] at count
  have e : v - u = 12 := by omega
  rw [e] at hM2
  rw [edgeWeight_eq u v (Nat.le_of_lt huv), e]
  omega

/-- **Exclusion of separation twelve.** Two odd returns with equal data are not twelve laps apart. -/
theorem twelve_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) :
    ¬ BlankReturnDataEq u v := by
  intro h
  obtain ⟨i, -, -, hw⟩ := twelve_lap_large_exists u v hu hv huv h12 h
  have := twelve_lap_north_le_six u v hu hv huv h12 h i
  omega

/-- **Lower bound.** Two different odd returns with equal data are at least fourteen laps apart. -/
theorem gap_fourteen (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    u + 14 ≤ v := by
  have g := gap_twelve u v hu hv huv h
  have e : v ≠ u + 12 := fun e => twelve_lap_exclusion u v hu hv huv e h
  omega

end TurmiteLean.Highways.PlateauTwelveLap
