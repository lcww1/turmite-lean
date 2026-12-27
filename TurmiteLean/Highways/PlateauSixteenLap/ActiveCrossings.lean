import TurmiteLean.Highways.PlateauSixteenLap.Arithmetic
import TurmiteLean.Highways.PlateauSixteenLap.SignedCornerTest

/-!
# Paired tallies, the eight active laps and the 4-4 split

**What is counted.** Every tally and every weight covers the laps t of the half-open interval [u, v), each lap once. The
lap at v is not counted. By `lap_crossings` the curve of a lap uses the south sides of row zero exactly at the origin and at
one odd column a, the crossing of the lap.

**Definitions.** A lap is active when its crossing satisfies |a| ≥ 3. For a nonzero even column i an active lap is inner
when a lies strictly between the origin and i, and outer otherwise. Outer includes the crossings on the opposite ray.

**Results.**
* `paired_tally_even`: for odd u ≤ v, a predicate that agrees at t and t + 1 for every even t of the interval, and agrees at
  u and v, holds on an even number of laps. The predicate is arbitrary and u = v is allowed.
* `active_crossing_classes`: the three classes of any lap in terms of its crossing.
* `sixteen_inactive_loops`, `eight_active_laps`: four laps have the west loop and crossing -1, four have the east loop and
  crossing 1, and the other eight are active. An inactive lap visits no cell above row zero, and no cell of row zero outside
  the columns -1, 0 and 1.
* `sixteen_horizontal_crossings`: which class a lap belongs to if it uses the west or the east side of (i, 0).
* `large_column_four_four`: at every large column four laps are inner and four are outer, and both horizontal weights are 3
  or 4. North weight seven is included.

**Scope.** Apart from the first two results, all are necessary conditions on a hypothetical pair with v = u + 16, equal blank
return data and origin weights of sum 16. It is not shown that such a pair exists, nor that none exists. A class count is
only an upper bound for the weight of the corresponding side: a lap of the class need not use that side. The signs of i and
a are independent, and no common ray of the crossings is assumed. No stage is evaluated.

**Route.** In the pairing lemma the tally up to an even offset has the parity of the two end indicators together. At W = 16
there are at least four loops of each kind and exactly four south uses at each neighbour of the origin, so the inclusion of
the loops in the south uses is an equality lap by lap. The signed corner test puts the laps using the two horizontal sides
of (i, 0) into different classes. At a large column each class therefore has at least three laps. The classes have eight
laps together, and the inner class is even by mirror pairing, which leaves four and four.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The lap at t crosses row zero at the column a, and |a| ≥ 3. -/
def ActiveCrossing (t : Nat) (a : Int) : Prop :=
  (a ≤ -3 ∨ 3 ≤ a) ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge a)

/-- The lap at t has an active crossing. -/
def ActiveLap (t : Nat) : Prop :=
  ∃ a : Int, ActiveCrossing t a

/-- The lap at t has an active crossing strictly between the origin and i. -/
def InnerCrossing (i : Int) (t : Nat) : Prop :=
  ∃ a : Int, ActiveCrossing t a ∧ ((0 < a ∧ a < i) ∨ (i < a ∧ a < 0))

/-- The lap at t is active and not inner. Its crossing may lie on the ray opposite to i. -/
def OuterCrossing (i : Int) (t : Nat) : Prop :=
  ActiveLap t ∧ ¬ InnerCrossing i t

/-! ## Tallies -/

open Classical in
/-- The contribution of the lap at u + k to a tally. -/
private noncomputable def slot (u k : Nat) (P : Nat → Prop) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem slot_one {u k : Nat} {P : Nat → Prop} (h : P (u+k)) : slot u k P = 1 := by
  unfold slot; exact ite_eq_left h

private theorem slot_zero {u k : Nat} {P : Nat → Prop} (h : ¬ P (u+k)) : slot u k P = 0 := by
  unfold slot; exact ite_eq_right h

private theorem slot_congr {u k u' k' : Nat} {P Q : Nat → Prop} (h : P (u+k) ↔ Q (u'+k')) :
    slot u k P = slot u' k' Q := by
  by_cases h' : Q (u'+k')
  · rw [slot_one h', slot_one (h.mpr h')]
  · rw [slot_zero h', slot_zero fun g => h' (h.mp g)]

private theorem slot_mono {u k : Nat} {P Q : Nat → Prop} (h : P (u+k) → Q (u+k)) : slot u k P ≤ slot u k Q := by
  by_cases h' : P (u+k)
  · rw [slot_one h', slot_one (h h')]
    exact Nat.le_refl 1
  · rw [slot_zero h']
    exact Nat.zero_le _

/-- Inclusion on the first n laps bounds the tally. -/
private theorem tally_mono (u : Nat) (P Q : Nat → Prop) : ∀ n, (∀ k, k < n → P (u+k) → Q (u+k)) →
    lapTally u P n ≤ lapTally u Q n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl 0
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := slot_mono (h n (Nat.lt_succ_self n))
    rw [tally_succ, tally_succ]
    omega

/-- Inclusion on the first n laps and no smaller tally give the converse inclusion there. -/
private theorem tally_converse (u : Nat) (P Q : Nat → Prop) : ∀ n, (∀ k, k < n → P (u+k) → Q (u+k)) →
    lapTally u Q n ≤ lapTally u P n → ∀ k, k < n → Q (u+k) → P (u+k) := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro h hle k hk hQ
    have h1 := tally_mono u P Q n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := slot_mono (h n (Nat.lt_succ_self n))
    rw [tally_succ, tally_succ] at hle
    by_cases e : k = n
    · subst e
      apply Classical.byContradiction
      intro hP
      rw [slot_one hQ, slot_zero hP] at hle
      omega
    · exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) (by omega) k (by omega) hQ

/-- A disjoint union of two classes on the first n laps. -/
private theorem tally_split (u : Nat) (P Q R : Nat → Prop) : ∀ n,
    (∀ k, k < n → (R (u+k) ↔ P (u+k) ∨ Q (u+k)) ∧ ¬ (P (u+k) ∧ Q (u+k))) →
    lapTally u R n = lapTally u P n + lapTally u Q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨hR, hd⟩ := h n (Nat.lt_succ_self n)
    have h2 : slot u n R = slot u n P + slot u n Q := by
      by_cases hP : P (u+n)
      · rw [slot_one hP, slot_zero fun hQ => hd ⟨hP, hQ⟩, slot_one (hR.mpr (Or.inl hP))]
      · by_cases hQ : Q (u+n)
        · rw [slot_zero hP, slot_one hQ, slot_one (hR.mpr (Or.inr hQ))]
        · rw [slot_zero hP, slot_zero hQ, slot_zero fun g => (hR.mp g).elim hP hQ]
    rw [tally_succ, tally_succ, tally_succ, h1, h2]
    omega

/-- The tally of all laps. -/
private theorem tally_true (u : Nat) : ∀ n, lapTally u (fun _ => True) n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [tally_succ, ih, slot_one trivial]

/-- The weight of a half-edge is the tally of the laps that use it. -/
private theorem weight_tally (u v : Nat) (huv : u ≤ v) (e : LatticeHalfEdge) :
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) e) (v-u) = edgeWeight u v e := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_succ, ih]
    show _ = indSum u e n + ind u n e
    by_cases g : OnGamma (lapIter (u+n) Parity.blank) e
    · rw [slot_one g, (ind_one_iff u n e).mpr g]
    · rw [slot_zero g, (ind_zero_iff u n e).mpr g]

/-- Up to an even offset the tally has the parity of the two end indicators together. -/
private theorem paired_prefix (u v : Nat) (hu : u % 2 = 1) (P : Nat → Prop)
    (hp : ∀ t : Nat, u ≤ t → t < v → t % 2 = 0 → (P t ↔ P (t+1))) :
    ∀ m, u + 2*m ≤ v → (lapTally u P (2*m) + slot u 0 P + slot u (2*m) P) % 2 = 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    show (0 + slot u 0 P + slot u 0 P) % 2 = 0
    omega
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 : slot u (2*m+1) P = slot u (2*m+1+1) P :=
      slot_congr (hp (u+(2*m+1)) (by omega) (by omega) (by omega))
    rw [show 2*(m+1) = 2*m+1+1 by omega, tally_succ, tally_succ]
    omega

/-- **Paired tallies.** Let u ≤ v be odd. If P agrees at t and t + 1 for every even t in [u, v), and agrees at u and v, then
P holds on an even number of laps of [u, v). -/
theorem paired_tally_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u ≤ v)
    (P : Nat → Prop)
    (hp : ∀ t : Nat, u ≤ t → t < v → t % 2 = 0 → (P t ↔ P (t+1)))
    (hj : P u ↔ P v) :
    lapTally u P (v-u) % 2 = 0 := by
  have h1 := paired_prefix u v hu P hp ((v-u)/2) (by omega)
  rw [show 2*((v-u)/2) = v-u by omega] at h1
  have h2 : slot u 0 P = slot u (v-u) P := slot_congr (by rw [Nat.add_sub_cancel' huv]; exact hj)
  omega

/-! ## The crossing of a lap -/

/-- An odd crossing of the lap at t is its only crossing besides the origin. -/
private theorem crossing_iff (t : Nat) (a : Int) (ha : a % 2 = 1)
    (hg : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) (x : Int) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge x) ↔ x = 0 ∨ x = a := by
  obtain ⟨b, -, hb⟩ := lap_crossings t 0
  rcases (hb a).mp hg with e | e
  · omega
  · subst e; exact hb x

private theorem crossing_exists (t : Nat) :
    ∃ a : Int, a % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge a) := by
  obtain ⟨a, ha, hb⟩ := lap_crossings t 0
  exact ⟨a, ha, (hb a).mpr (Or.inr rfl)⟩

/-- **Classes.** The classes of a lap in terms of its odd crossing a. This holds for every lap. -/
theorem active_crossing_classes (t : Nat) (a : Int) (ha : a % 2 = 1)
    (hg : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    (ActiveLap t ↔ a ≤ -3 ∨ 3 ≤ a) ∧
    (∀ z : Int, ActiveCrossing t z ↔ (a ≤ -3 ∨ 3 ≤ a) ∧ z = a) ∧
    ∀ i : Int,
      (InnerCrossing i t ↔ ActiveLap t ∧ ((0 < a ∧ a < i) ∨ (i < a ∧ a < 0))) ∧
      (OuterCrossing i t ↔ ActiveLap t ∧ ¬ ((0 < a ∧ a < i) ∨ (i < a ∧ a < 0))) := by
  have hz : ∀ z : Int, ActiveCrossing t z ↔ (a ≤ -3 ∨ 3 ≤ a) ∧ z = a := by
    intro z
    constructor
    · intro ⟨hb, hc⟩
      rcases (crossing_iff t a ha hg z).mp hc with e | e
      · omega
      · subst e; exact ⟨hb, rfl⟩
    · intro ⟨hb, e⟩
      subst e; exact ⟨hb, hg⟩
  have hA : ActiveLap t ↔ a ≤ -3 ∨ 3 ≤ a :=
    ⟨fun ⟨z, h⟩ => ((hz z).mp h).1, fun h => ⟨a, (hz a).mpr ⟨h, rfl⟩⟩⟩
  have hI : ∀ i : Int, InnerCrossing i t ↔ ActiveLap t ∧ ((0 < a ∧ a < i) ∨ (i < a ∧ a < 0)) := by
    intro i
    constructor
    · intro ⟨z, h, hc⟩
      have e := ((hz z).mp h).2
      subst e; exact ⟨⟨z, h⟩, hc⟩
    · intro ⟨h, hc⟩
      exact ⟨a, (hz a).mpr ⟨hA.mp h, rfl⟩, hc⟩
  refine ⟨hA, hz, fun i => ⟨hI i, ?_⟩⟩
  exact ⟨fun ⟨h, hn⟩ => ⟨h, fun hc => hn ((hI i).mpr ⟨h, hc⟩)⟩,
    fun ⟨h, hn⟩ => ⟨h, fun hc => hn ((hI i).mp hc).2⟩⟩

/-! ## The inactive laps -/

/-- The ports of a square lie in its two columns. -/
private theorem port_column {i j : Int} {p : LatticeHalfEdge} (hp : p ∈ squarePorts i j) :
    p.cell.1 = i ∨ p.cell.1 = i + 1 := by
  simp only [squarePorts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl

private theorem west_loop_crossing (t : Nat) (h : WestLoopAt t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1)) :=
  (west_loop_ports_iff t h _).mpr (by decide)

private theorem east_loop_crossing (t : Nat) (h : EastLoopAt t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge 1) :=
  (east_loop_ports_iff t h _).mpr (by decide)

/-- A lap with a loop visits no cell of row zero outside the columns -1, 0 and 1. -/
private theorem loop_row_zero (t : Nat) (hl : WestLoopAt t ∨ EastLoopAt t) (x : Cell)
    (hx : x.1 ≤ -2 ∨ 2 ≤ x.1) : visitCount (lapIter t Parity.blank) x = 0 := by
  rw [visitCount_zero_iff]
  intro s hg
  rcases hl with hw | he
  · have h : x.1 = -1 ∨ x.1 = -1 + 1 := port_column ((west_loop_ports_iff t hw _).mp hg)
    omega
  · have h : x.1 = 0 ∨ x.1 = 0 + 1 := port_column ((east_loop_ports_iff t he _).mp hg)
    omega

/-- At W = 16 each loop occurs at least four times, and each neighbour of the origin has south weight four. -/
private theorem loop_and_south_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    (4 ≤ lapTally u WestLoopAt (v-u) ∧
      lapTally u (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1))) (v-u) = 4) ∧
    (4 ≤ lapTally u EastLoopAt (v-u) ∧
      lapTally u (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge 1)) (v-u) = 4) := by
  have hl := loop_count_lower_bounds u v hu hv huv h
  obtain ⟨-, hX, hY⟩ := sixteen_lap_w16_counts u v hu hv huv h16 h hW
  have hle := Nat.le_of_lt huv
  exact ⟨⟨by omega, (weight_tally u v hle _).trans hX.2.1⟩, ⟨by omega, (weight_tally u v hle _).trans hY.2.1⟩⟩

/-- **The inactive laps.** At W = 16 the crossings -1 and 1 occur exactly on the laps with the west and the east loop. These
are the inactive laps, and they visit no cell above row zero and no cell of row zero outside the columns -1, 0 and 1. -/
theorem sixteen_inactive_loops (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    (WestLoopAt t ↔ OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1))) ∧
    (EastLoopAt t ↔ OnGamma (lapIter t Parity.blank) (axisHalfEdge 1)) ∧
    (¬ ActiveLap t ↔ WestLoopAt t ∨ EastLoopAt t) ∧
    (¬ ActiveLap t → ∀ x : Cell,
      (1 ≤ x.2 ∨ (x.2 = 0 ∧ (x.1 ≤ -2 ∨ 2 ≤ x.1))) →
      visitCount (lapIter t Parity.blank) x = 0) := by
  obtain ⟨⟨w1, w2⟩, e1, e2⟩ := loop_and_south_counts u v hu hv huv h16 h hW
  have et : u + (t-u) = t := Nat.add_sub_cancel' ht
  have hw : WestLoopAt t ↔ OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1)) := by
    refine ⟨west_loop_crossing t, fun hg => ?_⟩
    have key := tally_converse u WestLoopAt (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1))) (v-u)
      (fun k _ => west_loop_crossing (u+k)) (by omega) (t-u) (by omega)
    rw [et] at key
    exact key hg
  have he : EastLoopAt t ↔ OnGamma (lapIter t Parity.blank) (axisHalfEdge 1) := by
    refine ⟨east_loop_crossing t, fun hg => ?_⟩
    have key := tally_converse u EastLoopAt (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge 1)) (v-u)
      (fun k _ => east_loop_crossing (u+k)) (by omega) (t-u) (by omega)
    rw [et] at key
    exact key hg
  have hn : ¬ ActiveLap t ↔ WestLoopAt t ∨ EastLoopAt t := by
    obtain ⟨a, ha, hg⟩ := crossing_exists t
    rw [(active_crossing_classes t a ha hg).1, hw, he, crossing_iff t a ha hg, crossing_iff t a ha hg]
    omega
  refine ⟨hw, he, hn, fun hi x hx => ?_⟩
  rcases hx with hx | ⟨-, hx⟩
  · exact reflected_loop_above_zero t (hn.mp hi) x hx
  · exact loop_row_zero t (hn.mp hi) x hx

/-- **Eight active laps.** At W = 16 eight laps are active, four have the west loop and four the east loop. -/
theorem eight_active_laps (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    lapTally u ActiveLap (v-u) = 8 ∧
    lapTally u WestLoopAt (v-u) = 4 ∧ lapTally u EastLoopAt (v-u) = 4 := by
  obtain ⟨⟨w1, w2⟩, e1, e2⟩ := loop_and_south_counts u v hu hv huv h16 h hW
  have w3 := tally_mono u WestLoopAt (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1))) (v-u)
    fun k _ => west_loop_crossing (u+k)
  have e3 := tally_mono u EastLoopAt (fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge 1)) (v-u)
    fun k _ => east_loop_crossing (u+k)
  have s1 := tally_split u WestLoopAt EastLoopAt (fun t => ¬ ActiveLap t) (v-u) fun k hk =>
    ⟨(sixteen_inactive_loops u v hu hv huv h16 h hW (u+k) (by omega) (by omega)).2.2.1, fun ⟨hw, he⟩ => by
      rcases (crossing_iff (u+k) 1 (by decide) (east_loop_crossing _ he) (-1)).mp (west_loop_crossing _ hw) with e | e
      · omega
      · omega⟩
  have s2 := tally_split u ActiveLap (fun t => ¬ ActiveLap t) (fun _ => True) (v-u) fun k _ =>
    ⟨⟨fun _ => Classical.em _, fun _ => trivial⟩, fun g => g.2 g.1⟩
  rw [tally_true] at s2
  omega

/-! ## Horizontal sides and the split -/

/-- **Horizontal sides.** Let i be a nonzero even column. A lap using the west side of (i, 0) is inner for i > 0 and outer
for i < 0. A lap using the east side is outer for i > 0 and inner for i < 0. The converses are not claimed. -/
theorem sixteen_horizontal_crossings (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩ →
      ((0 < i ∧ InnerCrossing i t) ∨ (i < 0 ∧ OuterCrossing i t))) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ →
      ((0 < i ∧ OuterCrossing i t) ∨ (i < 0 ∧ InnerCrossing i t))) := by
  obtain ⟨a, ha, hg⟩ := crossing_exists t
  have active : ∀ s : Side, OnGamma (lapIter t Parity.blank) ⟨(i,0),s⟩ → ActiveLap t := by
    intro s hs
    apply Classical.byContradiction
    intro hn
    have hz := (sixteen_inactive_loops u v hu hv huv h16 h hW t ht htv).2.2.2 hn (i,0)
      (Or.inr ⟨rfl, by show i ≤ -2 ∨ 2 ≤ i; omega⟩)
    exact (visitCount_zero_iff _ _).mp hz s hs
  have test := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha (crossing_iff t a ha hg) i hi hne
  obtain ⟨hI, hO⟩ := (active_crossing_classes t a ha hg).2.2 i
  constructor
  · intro hs
    have hA := active _ hs
    rcases test.1 hs with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h0, hI.mpr ⟨hA, Or.inl ⟨h1, h2⟩⟩⟩
    · exact Or.inr ⟨h0, hO.mpr ⟨hA, by omega⟩⟩
  · intro hs
    have hA := active _ hs
    rcases test.2 hs with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl ⟨h0, hO.mpr ⟨hA, by omega⟩⟩
    · exact Or.inr ⟨h0, hI.mpr ⟨hA, Or.inr ⟨h1, h2⟩⟩⟩

/-- Laps with the same crossings are inner together. -/
private theorem inner_congr (i : Int) {t t' : Nat}
    (h : ∀ a : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge a) ↔
      OnGamma (lapIter t' Parity.blank) (axisHalfEdge a)) : InnerCrossing i t ↔ InnerCrossing i t' :=
  ⟨fun ⟨a, ⟨hb, hg⟩, hc⟩ => ⟨a, ⟨hb, (h a).mp hg⟩, hc⟩,
    fun ⟨a, ⟨hb, hg⟩, hc⟩ => ⟨a, ⟨hb, (h a).mpr hg⟩, hc⟩⟩

/-- The number of inner laps is even, for every pair of odd returns with equal data and every i. -/
private theorem inner_tally_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (i : Int) : lapTally u (InnerCrossing i) (v-u) % 2 = 0 := by
  refine paired_tally_even u v hu hv (Nat.le_of_lt huv) (InnerCrossing i)
    (fun t _ _ he => inner_congr i (mirror_pairing t he)) (inner_congr i fun a => ?_)
  rw [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]

/-- **The 4-4 split.** At W = 16 every large column has four inner and four outer laps, and both horizontal weights are 3
or 4. The class counts bound the weights from above. It is not claimed that all laps of a class use the side. -/
theorem large_column_four_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (i : Int) (hi : LargeColumn u v i) :
    lapTally u (InnerCrossing i) (v-u) = 4 ∧
    lapTally u (OuterCrossing i) (v-u) = 4 ∧
    (3 ≤ edgeWeight u v ⟨(i,0),Side.west⟩ ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 4) ∧
    (3 ≤ edgeWeight u v ⟨(i,0),Side.east⟩ ∧ edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 4) := by
  obtain ⟨hne, h2, h7⟩ := hi
  have hle := Nat.le_of_lt huv
  have low : 3 ≤ edgeWeight u v ⟨(i,0),Side.east⟩ ∧ 3 ≤ edgeWeight u v ⟨(i,0),Side.west⟩ := by
    rcases even_column_dichotomy u v hu hv huv h i h2 hne with ⟨h1, -⟩ | ⟨-, h3⟩
    · omega
    · exact h3
  have total := (eight_active_laps u v hu hv huv h16 h hW).1
  have split := tally_split u (InnerCrossing i) (OuterCrossing i) ActiveLap (v-u) fun k _ =>
    ⟨⟨fun hA => (Classical.em (InnerCrossing i (u+k))).elim Or.inl fun hn => Or.inr ⟨hA, hn⟩,
      fun g => g.elim (fun ⟨a, hc, _⟩ => ⟨a, hc⟩) fun g => g.1⟩, fun g => g.2.2 g.1⟩
  have even := inner_tally_even u v hu hv huv h i
  have side := fun k (hk : k < v-u) =>
    sixteen_horizontal_crossings u v hu hv huv h16 h hW i h2 hne (u+k) (by omega) (by omega)
  have wW := weight_tally u v hle ⟨(i,0),Side.west⟩
  have wE := weight_tally u v hle ⟨(i,0),Side.east⟩
  rcases (show 0 < i ∨ i < 0 by omega) with hs | hs
  · have bW := tally_mono u (fun t => OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩) (InnerCrossing i) (v-u)
      fun k hk hg => ((side k hk).1 hg).elim (fun g => g.2) fun g => absurd g.1 (by omega)
    have bE := tally_mono u (fun t => OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩) (OuterCrossing i) (v-u)
      fun k hk hg => ((side k hk).2 hg).elim (fun g => g.2) fun g => absurd g.1 (by omega)
    omega
  · have bW := tally_mono u (fun t => OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩) (OuterCrossing i) (v-u)
      fun k hk hg => ((side k hk).1 hg).elim (fun g => absurd g.1 (by omega)) fun g => g.2
    have bE := tally_mono u (fun t => OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩) (InnerCrossing i) (v-u)
      fun k hk hg => ((side k hk).2 hg).elim (fun g => absurd g.1 (by omega)) fun g => g.2
    omega

end TurmiteLean.Highways.PlateauSixteenLap
