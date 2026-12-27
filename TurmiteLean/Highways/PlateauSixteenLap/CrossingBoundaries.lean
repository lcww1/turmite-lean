import TurmiteLean.Highways.PlateauSixteenLap.ActiveCrossings

/-!
# One occupied ray and the two boundary columns of the active crossings

**Conventions.** Weights and tallies cover the laps t of the half-open interval [u, v). Columns are compared in their
physical order as integers, on either ray. A small even column is a nonzero even column of north weight at most one.

**Results.**
* `active_crossing_adjacent_large`: for odd returns u < v with equal data, an active crossing has a large neighbour. No
  value of v - u and no origin weight is assumed.
* `large_columns_one_ray`, `active_crossings_one_ray`: at v = u + 16 and origin weights of sum 16 all large columns and all
  active crossings lie on one common ray.
* `active_crossing_extreme`: an active crossing lies immediately outside the least or the greatest large column.
* `crossing_boundaries_exist`: there are odd columns L < R which are exactly the columns with an active crossing. Each has
  four south uses, L + 1 is the least and R - 1 the greatest large column, and L - 1 and R + 1 are small even columns.
* `boundary_crossing_classes`: at a large column i > 0 the inner laps are those crossing at L and the outer laps those
  crossing at R. For i < 0 the roles are exchanged. This uses only the predicate `CrossingBoundaries`.

**Scope.** The results are necessary conditions on a hypothetical pair of returns. It is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed, and it is not claimed that the large columns are contiguous. The inactive
crossings -1 and 1 and the origin are not active crossings. Nothing is said about the order in time of the crossings at L
and R. No stage is evaluated.

**Route.** An odd column with two small even neighbours has no south use. The inner and outer classes of a large
column have four laps each. If large columns lay on both rays, the inner laps of one would be exactly the outer laps of the
other, but a crossing beyond an extreme large column is outer for both. On one ray the inner classes of two large columns
are nested and hence equal, so no active crossing lies between two large columns.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- A nonzero even column of row zero with north weight at most one. -/
def SmallEvenColumn (u v : Nat) (i : Int) : Prop :=
  i ≠ 0 ∧ i % 2 = 0 ∧ edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 1

/-- The odd columns L < R bound the large columns, lie on one ray, are exactly the columns with an active crossing in
[u, v), and have four south uses each. Their neighbours away from the large columns are small. -/
def CrossingBoundaries (u v : Nat) (L R : Int) : Prop :=
  L % 2 = 1 ∧ R % 2 = 1 ∧ L + 1 ≤ R - 1 ∧ (R ≤ -3 ∨ 3 ≤ L) ∧
  LargeColumn u v (L+1) ∧ LargeColumn u v (R-1) ∧
  (∀ i : Int, LargeColumn u v i → L+1 ≤ i ∧ i ≤ R-1) ∧
  SmallEvenColumn u v (L-1) ∧ SmallEvenColumn u v (R+1) ∧
  (∀ a : Int, (∃ t : Nat, u ≤ t ∧ t < v ∧ ActiveCrossing t a) ↔ a = L ∨ a = R) ∧
  edgeWeight u v ⟨(L,0),Side.south⟩ = 4 ∧ edgeWeight u v ⟨(R,0),Side.south⟩ = 4

/-! ## Tallies -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem lapTally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := by
  unfold bit; exact ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := by
  unfold bit; exact ite_eq_right h

private theorem bit_mono {P Q : Nat → Prop} {t : Nat} (h : P t → Q t) : bit P t ≤ bit Q t := by
  by_cases h' : P t
  · rw [bit_one h', bit_one (h h')]
    exact Nat.le_refl 1
  · rw [bit_zero h']
    exact Nat.zero_le _

private theorem lapTally_mono (u : Nat) (P Q : Nat → Prop) : ∀ n, (∀ k, k < n → P (u+k) → Q (u+k)) →
    lapTally u P n ≤ lapTally u Q n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl 0
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := bit_mono (h n (Nat.lt_succ_self n))
    rw [lapTally_step, lapTally_step]
    omega

private theorem lapTally_converse (u : Nat) (P Q : Nat → Prop) : ∀ n, (∀ k, k < n → P (u+k) → Q (u+k)) →
    lapTally u Q n ≤ lapTally u P n → ∀ k, k < n → Q (u+k) → P (u+k) := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro h hle k hk hQ
    have h1 := lapTally_mono u P Q n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := bit_mono (h n (Nat.lt_succ_self n))
    rw [lapTally_step, lapTally_step] at hle
    by_cases e : k = n
    · subst e
      apply Classical.byContradiction
      intro hP
      rw [bit_one hQ, bit_zero hP] at hle
      omega
    · exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) (by omega) k (by omega) hQ

/-- Inclusion on [u, v) with equal tallies is agreement on [u, v). -/
private theorem window_agree (u v : Nat) (P Q : Nat → Prop) (h : ∀ t, u ≤ t → t < v → P t → Q t)
    (he : lapTally u P (v-u) = lapTally u Q (v-u)) (t : Nat) (ht : u ≤ t) (htv : t < v) : P t ↔ Q t := by
  have key := lapTally_converse u P Q (v-u) (fun k hk => h (u+k) (by omega) (by omega)) (by omega) (t-u) (by omega)
  rw [Nat.add_sub_cancel' ht] at key
  exact ⟨h t ht htv, key⟩

/-- Predicates that agree on [u, v) have equal tallies. -/
private theorem window_congr (u v : Nat) (P Q : Nat → Prop) (h : ∀ t, u ≤ t → t < v → (P t ↔ Q t)) :
    lapTally u P (v-u) = lapTally u Q (v-u) :=
  Nat.le_antisymm
    (lapTally_mono u P Q (v-u) fun k hk => (h (u+k) (by omega) (by omega)).mp)
    (lapTally_mono u Q P (v-u) fun k hk => (h (u+k) (by omega) (by omega)).mpr)

private theorem lapTally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ k, k < n ∧ P (u+k) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hP : P (u+n)
    · exact ⟨n, Nat.lt_succ_self n, hP⟩
    · rw [lapTally_step, bit_zero hP] at h
      obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩

/-- A positive tally over [u, v) has a lap in [u, v). -/
private theorem window_witness (u v : Nat) (P : Nat → Prop) (h : 0 < lapTally u P (v-u)) :
    ∃ t, u ≤ t ∧ t < v ∧ P t := by
  obtain ⟨k, hk, hP⟩ := lapTally_witness u P (v-u) h
  exact ⟨u+k, by omega, by omega, hP⟩

/-- The weight of a half-edge is the tally of the laps that use it. -/
private theorem lapTally_weight (u v : Nat) (huv : u ≤ v) (e : LatticeHalfEdge) :
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) e) (v-u) = edgeWeight u v e := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lapTally_step, ih]
    show _ = indSum u e n + ind u n e
    by_cases g : OnGamma (lapIter (u+n) Parity.blank) e
    · rw [(ind_one_iff u n e).mpr g, bit_one g]
    · rw [(ind_zero_iff u n e).mpr g, bit_zero g]

/-! ## The active crossing of a lap -/

private theorem active_odd {t : Nat} {a : Int} (ha : ActiveCrossing t a) : a % 2 = 1 := by
  obtain ⟨hf, hg⟩ := ha
  obtain ⟨b, hb, hiff⟩ := lap_crossings t 0
  rcases (hiff a).mp hg with e | e
  · omega
  · rw [e]; exact hb

private theorem active_unique {t : Nat} {a b : Int} (ha : ActiveCrossing t a) (hb : ActiveCrossing t b) : b = a :=
  (((active_crossing_classes t a (active_odd ha) ha.2).2.1 b).mp hb).2

private theorem inner_iff {t : Nat} {a : Int} (ha : ActiveCrossing t a) (i : Int) :
    InnerCrossing i t ↔ (0 < a ∧ a < i) ∨ (i < a ∧ a < 0) :=
  ⟨fun ⟨_, hb, hc⟩ => by have e := active_unique ha hb; subst e; exact hc, fun hc => ⟨a, ha, hc⟩⟩

private theorem outer_iff {t : Nat} {a : Int} (ha : ActiveCrossing t a) (i : Int) :
    OuterCrossing i t ↔ ¬ ((0 < a ∧ a < i) ∨ (i < a ∧ a < 0)) :=
  ⟨fun ⟨_, hn⟩ hc => hn ((inner_iff ha i).mpr hc), fun hc => ⟨⟨a, ha⟩, fun hn => hc ((inner_iff ha i).mp hn)⟩⟩

/-- A column of row zero whose two horizontal weights are at most one has no south use. -/
private theorem no_south_use (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (z : Int) (hE : edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1) (hW : edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1) :
    edgeWeight u v ⟨(z,0),Side.south⟩ = 0 := by
  have hle := Nat.le_of_lt huv
  have hS := edgeWeight_even u v huv _ (delta_south u v hu hv h z)
  have hns := indSum_ns_ew u (z,0) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hns
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h z
  have dN := delta_val u v ⟨(z,0),Side.north⟩
  have dE := delta_val u v ⟨(z,0),Side.east⟩
  have dW := delta_val u v ⟨(z,0),Side.west⟩
  have aN := countAt_add_edgeWeight hle ⟨(z,0),Side.north⟩
  have aE := countAt_add_edgeWeight hle ⟨(z,0),Side.east⟩
  have aW := countAt_add_edgeWeight hle ⟨(z,0),Side.west⟩
  omega

/-- **A large neighbour.** Let u < v be odd returns with equal data. Every active crossing of a lap of [u, v) is adjacent to
a large column. The separation v - u is arbitrary. -/
theorem active_crossing_adjacent_large (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v)
    (a : Int) (ha : ActiveCrossing t a) :
    LargeColumn u v (a-1) ∨ LargeColumn u v (a+1) := by
  apply Classical.byContradiction
  intro hno
  have hodd := active_odd ha
  have hfar := ha.1
  have small : ∀ i : Int, i % 2 = 0 → i ≠ 0 → ¬ LargeColumn u v i →
      edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1 := by
    intro i hi hne hl
    rcases even_column_dichotomy u v hu hv huv h i hi hne with ⟨-, h1⟩ | ⟨h7, -⟩
    · exact h1
    · exact absurd ⟨hne, hi, h7⟩ hl
  have nW := (small (a-1) (by omega) (by omega) fun g => hno (Or.inl g)).1
  have nE := (small (a+1) (by omega) (by omega) fun g => hno (Or.inr g)).2
  have eE := edgeWeight_east_west u v a
  have eW := edgeWeight_east_west u v (a-1)
  rw [Int.sub_add_cancel] at eW
  have h0 := no_south_use u v hu hv huv h a (by omega) (by omega)
  rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at h0
  have hk := (ind_zero_iff u (t-u) _).mp (indSum_zero_terms u _ (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at hk
  exact hk ha.2

/-! ## One ray -/

/-- **One ray for the large columns.** At v = u + 16 and origin weights of sum 16 the large columns are all negative or all
positive. -/
theorem large_columns_one_ray (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    (∀ i : Int, LargeColumn u v i → i < 0) ∨
    (∀ i : Int, LargeColumn u v i → 0 < i) := by
  have key : ∀ j i : Int, LargeColumn u v j → LargeColumn u v i → j < 0 → 0 < i → False := by
    intro j i hj hi hj0 hi0
    have fj := large_column_four_four u v hu hv huv h16 h hW j hj
    have fi := large_column_four_four u v hu hv huv h16 h hW i hi
    have agree := window_agree u v (InnerCrossing j) (OuterCrossing i)
      (fun t _ _ ⟨a, ha, hc⟩ => (outer_iff ha i).mpr (by omega)) (by rw [fj.1, fi.2.1])
    obtain ⟨k, z, ho⟩ := outer_large_column_exists u v hu hv huv h
    have hz := (outer_large_column_weights u v hu hv huv h k z ho).2.1
    obtain ⟨-, s, s', hs, hs', hs'', hg, -⟩ := outer_south_crossing u v hu hv huv h k z ho
    have hA : ActiveCrossing s z := ⟨hz, hg⟩
    have hs3 := agree s hs (by omega)
    rw [inner_iff hA j, outer_iff hA i] at hs3
    rcases ho.2 with ⟨h2, e, hmin⟩ | ⟨h2, e, hmax⟩
    · have := hmin j hj
      omega
    · have := hmax i hi
      omega
  by_cases hn : ∃ j : Int, LargeColumn u v j ∧ j < 0
  · obtain ⟨j, hj, hj0⟩ := hn
    refine Or.inl fun i hi => ?_
    have hne := hi.1
    have : ¬ 0 < i := key j i hj hi hj0
    omega
  · refine Or.inr fun i hi => ?_
    have hne := hi.1
    have : ¬ i < 0 := fun g => hn ⟨i, hi, g⟩
    omega

/-- **One ray for the active crossings.** The large columns and the active crossings lie on one common ray. -/
theorem active_crossings_one_ray (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    ((∀ i : Int, LargeColumn u v i → i < 0) ∧
      (∀ t : Nat, u ≤ t → t < v → ∀ a : Int, ActiveCrossing t a → a < 0)) ∨
    ((∀ i : Int, LargeColumn u v i → 0 < i) ∧
      (∀ t : Nat, u ≤ t → t < v → ∀ a : Int, ActiveCrossing t a → 0 < a)) := by
  rcases large_columns_one_ray u v hu hv huv h16 h hW with hs | hs
  · refine Or.inl ⟨hs, fun t ht htv a ha => ?_⟩
    have hf := ha.1
    rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ha with g | g
    · have := hs _ g; omega
    · have := hs _ g; omega
  · refine Or.inr ⟨hs, fun t ht htv a ha => ?_⟩
    have hf := ha.1
    rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ha with g | g
    · have := hs _ g; omega
    · have := hs _ g; omega

/-! ## Extremes -/

/-- No active crossing lies between two large columns. -/
private theorem same_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (i j : Int) (hi : LargeColumn u v i) (hj : LargeColumn u v j) (hij : i ≤ j)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (a : Int) (ha : ActiveCrossing t a) : ¬ (i < a ∧ a < j) := by
  have fi := (large_column_four_four u v hu hv huv h16 h hW i hi).1
  have fj := (large_column_four_four u v hu hv huv h16 h hW j hj).1
  rcases active_crossings_one_ray u v hu hv huv h16 h hW with ⟨hs, ho⟩ | ⟨hs, ho⟩
  · have a0 := ho t ht htv a ha
    have key := window_agree u v (InnerCrossing j) (InnerCrossing i)
      (fun s hs1 hs2 ⟨b, hb, hc⟩ => ⟨b, hb, by have := ho s hs1 hs2 b hb; omega⟩) (by rw [fi, fj]) t ht htv
    rw [inner_iff ha, inner_iff ha] at key
    omega
  · have a0 := ho t ht htv a ha
    have key := window_agree u v (InnerCrossing i) (InnerCrossing j)
      (fun s hs1 hs2 ⟨b, hb, hc⟩ => ⟨b, hb, by have := ho s hs1 hs2 b hb; omega⟩) (by rw [fi, fj]) t ht htv
    rw [inner_iff ha, inner_iff ha] at key
    omega

/-- **Extreme neighbours.** An active crossing lies immediately below the least large column or immediately above the
greatest one. -/
theorem active_crossing_extreme (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (t : Nat) (ht : u ≤ t) (htv : t < v)
    (a : Int) (ha : ActiveCrossing t a) :
    (LargeColumn u v (a+1) ∧ ∀ i : Int, LargeColumn u v i → a+1 ≤ i) ∨
    (LargeColumn u v (a-1) ∧ ∀ i : Int, LargeColumn u v i → i ≤ a-1) := by
  have hodd := active_odd ha
  rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ha with g | g
  · refine Or.inr ⟨g, fun i hi => ?_⟩
    have he := hi.2.1
    by_cases hc : i ≤ a - 1
    · exact hc
    · have := same_side u v hu hv huv h16 h hW (a-1) i g hi (by omega) t ht htv a ha
      omega
  · refine Or.inl ⟨g, fun i hi => ?_⟩
    have he := hi.2.1
    by_cases hc : a + 1 ≤ i
    · exact hc
    · have := same_side u v hu hv huv h16 h hW i (a+1) hi g (by omega) t ht htv a ha
      omega

/-! ## The two boundary columns -/

/-- The classes of a lap whose active crossing can only be L or R, at a column i between them. -/
private theorem confined_classes (L R : Int) (hside : R ≤ -3 ∨ 3 ≤ L) (i : Int) (hL : L < i) (hR : i < R) (t : Nat)
    (hsup : ∀ a : Int, ActiveCrossing t a → a = L ∨ a = R) :
    (ActiveLap t ↔ ActiveCrossing t L ∨ ActiveCrossing t R) ∧
    ¬ (ActiveCrossing t L ∧ ActiveCrossing t R) ∧
    (0 < i → (InnerCrossing i t ↔ ActiveCrossing t L) ∧
      (OuterCrossing i t ↔ ActiveCrossing t R)) ∧
    (i < 0 → (InnerCrossing i t ↔ ActiveCrossing t R) ∧
      (OuterCrossing i t ↔ ActiveCrossing t L)) := by
  have hA : ActiveLap t ↔ ActiveCrossing t L ∨ ActiveCrossing t R := by
    constructor
    · intro ⟨a, ha⟩
      rcases hsup a ha with e | e
      · subst e; exact Or.inl ha
      · subst e; exact Or.inr ha
    · intro g
      exact g.elim (fun g => ⟨L, g⟩) fun g => ⟨R, g⟩
  have hN : ¬ (ActiveCrossing t L ∧ ActiveCrossing t R) := fun ⟨g1, g2⟩ => by
    have := active_unique g1 g2
    omega
  refine ⟨hA, hN, fun h0 => ?_, fun h0 => ?_⟩
  · have hI : InnerCrossing i t ↔ ActiveCrossing t L := by
      constructor
      · intro ⟨a, ha, hc⟩
        rcases hsup a ha with e | e
        · subst e; exact ha
        · omega
      · intro g; exact ⟨L, g, by omega⟩
    refine ⟨hI, fun ⟨g1, g2⟩ => (hA.mp g1).elim (fun g => absurd (hI.mpr g) g2) id, fun g => ?_⟩
    exact ⟨⟨R, g⟩, fun g' => hN ⟨hI.mp g', g⟩⟩
  · have hI : InnerCrossing i t ↔ ActiveCrossing t R := by
      constructor
      · intro ⟨a, ha, hc⟩
        rcases hsup a ha with e | e
        · omega
        · subst e; exact ha
      · intro g; exact ⟨R, g, by omega⟩
    refine ⟨hI, fun ⟨g1, g2⟩ => (hA.mp g1).elim id (fun g => absurd (hI.mpr g) g2), fun g => ?_⟩
    exact ⟨⟨L, g⟩, fun g' => hN ⟨g, hI.mp g'⟩⟩

/-- Two active crossings on either side of a large column are the boundary columns. -/
private theorem boundaries_of_crossings (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (i : Int) (hi : LargeColumn u v i)
    (L : Int) (hLi : L < i) (s : Nat) (hs : u ≤ s) (hsv : s < v) (hL : ActiveCrossing s L)
    (R : Int) (hiR : i < R) (r : Nat) (hr : u ≤ r) (hrv : r < v) (hR : ActiveCrossing r R) :
    CrossingBoundaries u v L R := by
  have oL := active_odd hL
  have oR := active_odd hR
  have fL := hL.1
  have fR := hR.1
  have hside : R ≤ -3 ∨ 3 ≤ L := by
    rcases active_crossings_one_ray u v hu hv huv h16 h hW with ⟨-, ho⟩ | ⟨-, ho⟩
    · have := ho r hr hrv R hR; omega
    · have := ho s hs hsv L hL; omega
  have eL : LargeColumn u v (L+1) ∧ ∀ i : Int, LargeColumn u v i → L+1 ≤ i := by
    rcases active_crossing_extreme u v hu hv huv h16 h hW s hs hsv L hL with g | ⟨-, g⟩
    · exact g
    · have := g i hi; omega
  have eR : LargeColumn u v (R-1) ∧ ∀ i : Int, LargeColumn u v i → i ≤ R-1 := by
    rcases active_crossing_extreme u v hu hv huv h16 h hW r hr hrv R hR with ⟨-, g⟩ | g
    · have := g i hi; omega
    · exact g
  have small : ∀ j : Int, j % 2 = 0 → j ≠ 0 → ¬ LargeColumn u v j → SmallEvenColumn u v j := by
    intro j hj hne hl
    rcases even_column_dichotomy u v hu hv huv h j hj hne with ⟨h1, -⟩ | ⟨h7, -⟩
    · exact ⟨hne, hj, h1⟩
    · exact absurd ⟨hne, hj, h7⟩ hl
  have hsup : ∀ t : Nat, u ≤ t → t < v → ∀ a : Int, ActiveCrossing t a → a = L ∨ a = R := by
    intro t ht htv a ha
    rcases active_crossing_extreme u v hu hv huv h16 h hW t ht htv a ha with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · have h1 := g2 _ eL.1
      have h2 := eL.2 _ g1
      exact Or.inl (by omega)
    · have h1 := g2 _ eR.1
      have h2 := eR.2 _ g1
      exact Or.inr (by omega)
  have hle := Nat.le_of_lt huv
  have four := large_column_four_four u v hu hv huv h16 h hW i hi
  have south : ∀ (z : Int) (P : Nat → Prop), (z ≤ -3 ∨ 3 ≤ z) → lapTally u P (v-u) = 4 →
      (∀ t, u ≤ t → t < v → (P t ↔ ActiveCrossing t z)) → edgeWeight u v ⟨(z,0),Side.south⟩ = 4 := by
    intro z P hz hP hiff
    rw [← hP, ← lapTally_weight u v hle ⟨(z,0),Side.south⟩]
    exact (window_congr u v P _ fun t ht htv => (hiff t ht htv).trans ⟨fun g => g.2, fun g => ⟨hz, g⟩⟩).symm
  have cls := fun t ht htv => confined_classes L R hside i hLi hiR t (hsup t ht htv)
  have hsouth : edgeWeight u v ⟨(L,0),Side.south⟩ = 4 ∧ edgeWeight u v ⟨(R,0),Side.south⟩ = 4 := by
    rcases (show 0 < i ∨ i < 0 by omega) with h0 | h0
    · exact ⟨south L _ fL four.1 fun t ht htv => ((cls t ht htv).2.2.1 h0).1,
        south R _ fR four.2.1 fun t ht htv => ((cls t ht htv).2.2.1 h0).2⟩
    · exact ⟨south L _ fL four.2.1 fun t ht htv => ((cls t ht htv).2.2.2 h0).2,
        south R _ fR four.1 fun t ht htv => ((cls t ht htv).2.2.2 h0).1⟩
  have b1 := eL.2 i hi
  have b2 := eR.2 i hi
  refine ⟨oL, oR, by omega, hside, eL.1, eR.1, fun j hj => ⟨eL.2 j hj, eR.2 j hj⟩,
    small (L-1) (by omega) (by omega) fun g => ?_, small (R+1) (by omega) (by omega) fun g => ?_,
    fun a => ⟨fun ⟨t, ht, htv, ha⟩ => hsup t ht htv a ha, fun g => ?_⟩, hsouth⟩
  · have := eL.2 _ g; omega
  · have := eR.2 _ g; omega
  · rcases g with e | e
    · subst e; exact ⟨s, hs, hsv, hL⟩
    · subst e; exact ⟨r, hr, hrv, hR⟩

/-- **Two boundary columns.** At v = u + 16 and origin weights of sum 16 the active crossings are confined to two odd
columns, immediately below the least and immediately above the greatest large column, with four south uses each. -/
theorem crossing_boundaries_exist (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    ∃ L R : Int, CrossingBoundaries u v L R := by
  obtain ⟨i, hi⟩ := large_column_exists u v hu hv huv h
  have he := hi.2.1
  obtain ⟨fI, fO, -⟩ := large_column_four_four u v hu hv huv h16 h hW i hi
  obtain ⟨s, hs, hsv, a, ha, hc⟩ := window_witness u v (InnerCrossing i) (by omega)
  obtain ⟨r, hr, hrv, ⟨b, hb⟩, hn⟩ := window_witness u v (OuterCrossing i) (by omega)
  rw [inner_iff hb i] at hn
  have ob := active_odd hb
  rcases active_crossings_one_ray u v hu hv huv h16 h hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have i0 := h1 i hi
    have b0 := h2 r hr hrv b hb
    exact ⟨b, a, boundaries_of_crossings u v hu hv huv h16 h hW i hi b (by omega) r hr hrv hb a (by omega) s hs hsv ha⟩
  · have i0 := h1 i hi
    have b0 := h2 r hr hrv b hb
    exact ⟨a, b, boundaries_of_crossings u v hu hv huv h16 h hW i hi a (by omega) s hs hsv ha b (by omega) r hr hrv hb⟩

/-- **Classes at the boundaries.** A lap of [u, v) is active exactly if it crosses at L or at R, and never at both. At a
large column i > 0 the crossing at L is inner and the one at R outer. For i < 0 the roles are exchanged. -/
theorem boundary_crossing_classes (u v : Nat) (L R : Int) (hb : CrossingBoundaries u v L R)
    (i : Int) (hi : LargeColumn u v i) (t : Nat) (ht : u ≤ t) (htv : t < v) :
    (ActiveLap t ↔ ActiveCrossing t L ∨ ActiveCrossing t R) ∧
    ¬ (ActiveCrossing t L ∧ ActiveCrossing t R) ∧
    (0 < i → (InnerCrossing i t ↔ ActiveCrossing t L) ∧
      (OuterCrossing i t ↔ ActiveCrossing t R)) ∧
    (i < 0 → (InnerCrossing i t ↔ ActiveCrossing t R) ∧
      (OuterCrossing i t ↔ ActiveCrossing t L)) := by
  obtain ⟨-, -, -, hside, -, -, hbd, -, -, hsup, -⟩ := hb
  have hi' := hbd i hi
  exact confined_classes L R hside i (by omega) (by omega) t fun a ha => (hsup a).mp ⟨t, ht, htv, ha⟩

end TurmiteLean.Highways.PlateauSixteenLap
