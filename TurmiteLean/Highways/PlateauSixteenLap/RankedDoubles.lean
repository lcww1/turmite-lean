import TurmiteLean.Highways.PlateauSixteenLap.CrossingOrder

/-!
# The boundary doubles at active ranks 4 and 6 and their links in row one

**Conventions.** The rank of a lap s of [u, v) is the number of active laps in [u, s), so ranks start at zero and inactive
laps may intervene. A is the boundary crossed by the first two active laps and B is the other one. L < R are the same two
boundaries ordered as integers, on either ray. At a boundary z the side m points to the adjacent large column.

**Results.** Let u < v be odd returns with equal data, v = u + 16 and origin weights of sum 16.
* `thirds_in_crossing_order`: in the order A A B B A A B B the third crossing at A has rank 4 and the third crossing at B
  has rank 6. This statement needs only the order itself.
* `ranked_boundary_doubles`: the double at A is the active lap of rank 4, the double at B the active lap of rank 6. They are
  the fifth and the seventh active lap.
* `boundary_upper_links`: let d be the double lap at z. In the window (z, 1) uses its south side exactly at d and the side
  opposite to m at most at d. On every other lap (z, 1) is unvisited or has a single visit through north and m.
* `doubles_fifth_seventh`: the pair, the orientation, the ranks and these links from the usual hypotheses, for any witnesses
  L and R. The south side of the cell above the large column next to A is used exactly on the active laps.

**Scope.** The results are necessary conditions on a hypothetical pair of returns; it is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed. The ranked doubles are those at the two cells (A, 0) and (B, 0) only. It is
not claimed that (z, 1) uses the side opposite to m at d. The profile of the large column next to A is not claimed for the
large column next to B. No stage is evaluated.

**Route.** A prefix with k active laps has 2 * (k / 4) + min (k % 4) 2 crossings at A and the other ones at B. Two earlier
crossings and the column of the double fix k. For the links, the small even neighbour of z lies beyond both boundaries, so
the corner of its side towards z is eligible on every active lap. When this side is unused, the parallel side in row one is
unused too, by `row_above_exclusion`. The inactive laps do not reach row one.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The lap s is active and exactly k active laps of [u, s) precede it. -/
def AtActiveRank (u s k : Nat) : Prop :=
  ActiveLap s ∧ lapTally u ActiveLap (s-u) = k

/-- The lap d is the double at the boundary z and the third crossing there. It has active rank k, and the laps of [u, v)
with a double visit to (z, 0) are exactly those of active rank k. -/
def RankedBoundaryDouble (u v : Nat) (z : Int) (m : Side) (d k : Nat) : Prop :=
  BoundaryDouble u v z m d ∧ ThirdBoundaryCrossing u v z d ∧
  AtActiveRank u d k ∧
  ∀ s : Nat, u ≤ s → s < v →
    (visitCount (lapIter s Parity.blank) (z,0) = 2 ↔ AtActiveRank u s k)

/-- The links of (z, 1): south is used exactly at d and the side opposite to m at most at d. On every other lap of [u, v) the
cell is unvisited or has a single visit through north and m. -/
def UpperBoundaryLinks (u v : Nat) (z : Int) (m : Side) (d : Nat) : Prop :=
  ∀ s : Nat, u ≤ s → s < v →
    (OnGamma (lapIter s Parity.blank) ⟨(z,1),Side.south⟩ ↔ s = d) ∧
    (OnGamma (lapIter s Parity.blank) ⟨(z,1),m.opposite⟩ → s = d) ∧
    (s ≠ d →
      (visitCount (lapIter s Parity.blank) (z,1) = 0 ∨
       (visitCount (lapIter s Parity.blank) (z,1) = 1 ∧
        OnGamma (lapIter s Parity.blank) ⟨(z,1),m⟩ ∧
        OnGamma (lapIter s Parity.blank) ⟨(z,1),Side.north⟩ ∧
        (tiling (lapIter s Parity.blank) (z,1)).mate Side.south = m.opposite)))

/-! ## Crossings in a prefix -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem lapTally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := by
  unfold bit; exact ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := by
  unfold bit; exact ite_eq_right h

/-- In the order A A B B A A B B a lap crosses at A exactly when it is active with rank 0 or 1 modulo four, and at B exactly
when it is active with rank 2 or 3 modulo four. -/
private theorem order_columns {u v : Nat} {A B : Int} (ho : AABBAABB u v A B) (s : Nat) (hs : u ≤ s) (hsv : s < v) :
    (ActiveCrossing s A ↔ ActiveLap s ∧ lapTally u ActiveLap (s-u) % 4 < 2) ∧
    (ActiveCrossing s B ↔ ActiveLap s ∧ ¬ lapTally u ActiveLap (s-u) % 4 < 2) := by
  obtain ⟨hne, -, hc⟩ := ho
  constructor
  · constructor
    · intro g
      have e := (hc s hs hsv ⟨A, g⟩ A).mp g
      refine ⟨⟨A, g⟩, Classical.byContradiction fun hk => hne ?_⟩
      rwa [ite_eq_right hk] at e
    · intro ⟨ha, hk⟩
      exact (hc s hs hsv ha A).mpr (ite_eq_left hk).symm
  · constructor
    · intro g
      have e := (hc s hs hsv ⟨B, g⟩ B).mp g
      refine ⟨⟨B, g⟩, fun hk => hne ?_⟩
      rw [ite_eq_left hk] at e
      exact e.symm
    · intro ⟨ha, hk⟩
      exact (hc s hs hsv ha B).mpr (ite_eq_right hk).symm

/-- **Prefix counts.** After k active laps there are 2 * (k / 4) + min (k % 4) 2 crossings at A. The others are at B. -/
private theorem prefix_counts {u v : Nat} {A B : Int} (ho : AABBAABB u v A B) : ∀ n, n ≤ v - u →
    lapTally u (fun s => ActiveCrossing s A) n =
      2 * (lapTally u ActiveLap n / 4) + min (lapTally u ActiveLap n % 4) 2 ∧
    lapTally u (fun s => ActiveCrossing s A) n + lapTally u (fun s => ActiveCrossing s B) n =
      lapTally u ActiveLap n := by
  intro n
  induction n with
  | zero =>
    intro _
    have z : ∀ P : Nat → Prop, lapTally u P 0 = 0 := fun _ => rfl
    rw [z, z, z]
    omega
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨cA, cB⟩ := order_columns ho (u+n) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at cA cB
    rw [lapTally_step, lapTally_step, lapTally_step]
    by_cases ha : ActiveLap (u+n)
    · rw [bit_one ha]
      by_cases hk : lapTally u ActiveLap n % 4 < 2
      · rw [bit_one (P := fun s => ActiveCrossing s A) (cA.mpr ⟨ha, hk⟩),
          bit_zero (P := fun s => ActiveCrossing s B) fun g => (cB.mp g).2 hk]
        omega
      · rw [bit_zero (P := fun s => ActiveCrossing s A) fun g => hk (cA.mp g).2,
          bit_one (P := fun s => ActiveCrossing s B) (cB.mpr ⟨ha, hk⟩)]
        omega
    · rw [bit_zero ha, bit_zero (P := fun s => ActiveCrossing s A) fun g => ha (cA.mp g).1,
        bit_zero (P := fun s => ActiveCrossing s B) fun g => ha (cB.mp g).1]
      omega

/-- Two active laps of the window with the same rank are equal. -/
private theorem rank_unique {u v : Nat} (he : EightActiveSlots u v) {s r k : Nat} (hs : u ≤ s) (hsv : s < v)
    (hr : u ≤ r) (hrv : r < v) (h1 : AtActiveRank u s k) (h2 : AtActiveRank u r k) : s = r := by
  obtain ⟨-, -, -, strict⟩ := he
  obtain ⟨a1, e1⟩ := h1
  obtain ⟨a2, e2⟩ := h2
  rcases Nat.lt_trichotomy s r with g | g | g
  · have := strict s r hs g hrv a1; omega
  · exact g
  · have := strict r s hr g hsv a2; omega

/-- **Ranks of the third crossings.** The third crossing at A has rank 4, the third crossing at B has rank 6. -/
theorem thirds_in_crossing_order (u v : Nat) (A B : Int) (dA dB : Nat)
    (ho : AABBAABB u v A B)
    (ha : ThirdBoundaryCrossing u v A dA) (hb : ThirdBoundaryCrossing u v B dB) :
    AtActiveRank u dA 4 ∧ AtActiveRank u dB 6 ∧ dA < dB := by
  obtain ⟨hA, hAv, cA, tA, -⟩ := ha
  obtain ⟨hB, hBv, cB, tB, -⟩ := hb
  obtain ⟨aA, kA⟩ := (order_columns ho dA hA hAv).1.mp cA
  obtain ⟨aB, kB⟩ := (order_columns ho dB hB hBv).2.mp cB
  have pA := prefix_counts ho (dA-u) (by omega)
  have pB := prefix_counts ho (dB-u) (by omega)
  have rA : lapTally u ActiveLap (dA-u) = 4 := by omega
  have rB : lapTally u ActiveLap (dB-u) = 6 := by omega
  refine ⟨⟨aA, rA⟩, ⟨aB, rB⟩, ?_⟩
  obtain ⟨-, ⟨-, -, -, strict⟩, -⟩ := ho
  rcases Nat.lt_trichotomy dA dB with g | g | g
  · exact g
  · rw [g] at rA; omega
  · have := strict dB dA hB g hAv aB; omega

/-- A double with a known rank is the only double, and its rank determines it. -/
private theorem ranked_of {u v : Nat} {z : Int} {m : Side} {d k : Nat} (he : EightActiveSlots u v)
    (hd : BoundaryDouble u v z m d) (ht : ThirdBoundaryCrossing u v z d) (hr : AtActiveRank u d k) :
    RankedBoundaryDouble u v z m d k := by
  refine ⟨hd, ht, hr, fun s hs hsv => ?_⟩
  obtain ⟨hud, hdv, -, -, -, hp⟩ := hd
  have h2 := (hp s hs hsv).2.2.2.1
  constructor
  · intro g
    rw [h2.mp g]; exact hr
  · intro g
    exact h2.mpr (rank_unique he hs hsv hud hdv g hr)

/-- **The ranked doubles.** The double at A has active rank 4 and the double at B has active rank 6. -/
theorem ranked_boundary_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (A B i : Int) (m : Side) (hl : BoundaryLayout L R A B i m)
    (ho : AABBAABB u v A B) :
    ∃ dA dB : Nat, dA < dB ∧
      RankedBoundaryDouble u v A m dA 4 ∧ RankedBoundaryDouble u v B m.opposite dB 6 := by
  obtain ⟨dL, dR, -, hL, tL, hR, tR⟩ := both_boundary_thirds u v hu hv huv h16 h hW L R hb
  have he := ho.2.1
  rcases hl with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
  · obtain ⟨r1, r2, hlt⟩ := thirds_in_crossing_order u v _ _ dL dR ho tL tR
    exact ⟨dL, dR, hlt, ranked_of he hL tL r1, ranked_of he hR tR r2⟩
  · obtain ⟨r1, r2, hlt⟩ := thirds_in_crossing_order u v _ _ dR dL ho tR tL
    exact ⟨dR, dL, hlt, ranked_of he hR tR r1, ranked_of he hL tL r2⟩

/-! ## The links in row one -/

private theorem south_cases (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    T.mate Side.south = m ∨ T.mate Side.south = m.opposite := by
  rcases hm with rfl | rfl <;> cases T <;> decide

/-- On an active lap of the window, if the outward side of a boundary cell is unused, so is the parallel side in row one. -/
private theorem outward_exclusion {u v : Nat} {L R : Int} (hb : CrossingBoundaries u v L R)
    {z : Int} {m : Side} (hz : BoundarySite L R z m) (s : Nat) (hs : u ≤ s) (hsv : s < v) (ha : ActiveLap s)
    (hn : ¬ OnGamma (lapIter s Parity.blank) ⟨(z,0),m.opposite⟩) :
    ¬ OnGamma (lapIter s Parity.blank) ⟨(z,1),m.opposite⟩ := by
  obtain ⟨oL, oR, hLR, hray, -, -, -, -, -, hsupp, -⟩ := hb
  obtain ⟨a, ha⟩ := ha
  have hloc := (hsupp a).mp ⟨s, hs, hsv, ha⟩
  have hodd : a % 2 = 1 := by omega
  -- the south uses of row zero
  obtain ⟨b, -, hb'⟩ := lap_crossings s 0
  have hcross : ∀ x : Int, (tiling (lapIter s Parity.blank)).CurveConnected axisEdge ⟨(x,0),Side.south⟩ ↔
      x = 0 ∨ x = a := by
    intro x
    rcases (hb' a).mp ha.2 with e | e
    · omega
    · subst e; exact hb' x
  intro hg
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the small neighbour lies to the west
    have key := (row_above_exclusion (tiling (lapIter s Parity.blank)) axisEdge a hodd hcross (z-1) (by omega)
      (by omega)).2 (by unfold EastOK; omega)
    exact key (fun g => hn ((onGamma_cross (lapIter s Parity.blank) ⟨(z,0),Side.west⟩).mp g))
      ((onGamma_cross (lapIter s Parity.blank) ⟨(z,1),Side.west⟩).mpr hg)
  · -- the small neighbour lies to the east
    have key := (row_above_exclusion (tiling (lapIter s Parity.blank)) axisEdge a hodd hcross (z+1) (by omega)
      (by omega)).1 (by unfold WestOK; omega)
    exact key (fun g => hn ((onGamma_cross (lapIter s Parity.blank) ⟨(z,0),Side.east⟩).mp g))
      ((onGamma_cross (lapIter s Parity.blank) ⟨(z,1),Side.east⟩).mpr hg)

/-- A cell whose south side and side opposite to m are unused is unvisited, or has a single visit through north and m. -/
private theorem upper_profile (s : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hS : ¬ OnGamma (lapIter s Parity.blank) ⟨x,Side.south⟩)
    (hO : ¬ OnGamma (lapIter s Parity.blank) ⟨x,m.opposite⟩) :
    visitCount (lapIter s Parity.blank) x = 0 ∨
    (visitCount (lapIter s Parity.blank) x = 1 ∧
      OnGamma (lapIter s Parity.blank) ⟨x,m⟩ ∧
      OnGamma (lapIter s Parity.blank) ⟨x,Side.north⟩ ∧
      (tiling (lapIter s Parity.blank) x).mate Side.south = m.opposite) := by
  have h1 : ind s 0 ⟨x,Side.north⟩ + ind s 0 ⟨x,Side.south⟩ = visitCount (lapIter s Parity.blank) x := ind_ns s 0 x
  have h2 : ind s 0 ⟨x,m⟩ + ind s 0 ⟨x,m.opposite⟩ = visitCount (lapIter s Parity.blank) x := ind_opp s 0 x m
  have zS := (ind_zero_iff s 0 ⟨x,Side.south⟩).mpr hS
  have zO := (ind_zero_iff s 0 ⟨x,m.opposite⟩).mpr hO
  have le := ind_le_one s 0 ⟨x,Side.north⟩
  by_cases hc : visitCount (lapIter s Parity.blank) x = 0
  · exact Or.inl hc
  · have gm : OnGamma (lapIter s Parity.blank) ⟨x,m⟩ := (ind_one_iff s 0 ⟨x,m⟩).mp (by omega)
    have gN : OnGamma (lapIter s Parity.blank) ⟨x,Side.north⟩ := (ind_one_iff s 0 ⟨x,Side.north⟩).mp (by omega)
    refine Or.inr ⟨by omega, gm, gN, ?_⟩
    rcases south_cases (tiling (lapIter s Parity.blank) x) m hm with e | e
    · have hmate := onGamma_mate (lapIter s Parity.blank) x Side.south
      rw [e] at hmate
      exact absurd (hmate.mp gm) hS
    · exact e

/-- **The links above a boundary.** For the double lap d at z, the cell (z, 1) uses south exactly at d and the side opposite
to m at most at d. On the other laps it is unvisited or has a single visit through north and m. -/
theorem boundary_upper_links (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) (d : Nat)
    (hd : BoundaryDouble u v z m d) :
    UpperBoundaryLinks u v z m d := by
  intro s hs hsv
  obtain ⟨-, -, -, -, -, hp⟩ := hd
  obtain ⟨-, pO, pN, -⟩ := hp s hs hsv
  have hS : OnGamma (lapIter s Parity.blank) ⟨(z,1),Side.south⟩ ↔ s = d :=
    (onGamma_cross (lapIter s Parity.blank) ⟨(z,0),Side.north⟩).trans pN
  have hO : OnGamma (lapIter s Parity.blank) ⟨(z,1),m.opposite⟩ → s = d := by
    intro hg
    apply Classical.byContradiction
    intro hne
    by_cases ha : ActiveLap s
    · exact outward_exclusion hb hz s hs hsv ha (fun g => hne (pO.mp g)) hg
    · have hc := (sixteen_inactive_loops u v hu hv huv h16 h hW s hs hsv).2.2.2 ha (z,1) (Or.inl (Int.le_refl 1))
      exact (visitCount_zero_iff _ _).mp hc _ hg
  have hm : m = Side.east ∨ m = Side.west := by
    rcases hz with ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl e
    · exact Or.inr e
  exact ⟨hS, hO, fun hne => upper_profile s (z,1) m hm (fun g => hne (hS.mp g)) fun g => hne (hO g)⟩

/-- **The fifth and the seventh active lap.** For any witnesses L and R, derive the first active pair, its orientation, the
crossing order, the double at A of rank 4, the double at B of rank 6 and the links of the cells above A, B and i. -/
theorem doubles_fifth_seventh (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    ∃ (t : Nat) (A B i : Int) (m : Side) (dA dB : Nat),
      FirstActivePair u v t A ∧ BoundaryLayout L R A B i m ∧
      FirstColumnVisits u v i m ∧ AABBAABB u v A B ∧ dA < dB ∧
      RankedBoundaryDouble u v A m dA 4 ∧ RankedBoundaryDouble u v B m.opposite dB 6 ∧
      UpperBoundaryLinks u v A m dA ∧ UpperBoundaryLinks u v B m.opposite dB ∧
      ∀ s : Nat, u ≤ s → s < v →
        (OnGamma (lapIter s Parity.blank) ⟨(i,1),Side.south⟩ ↔ ActiveLap s) ∧
        (OnGamma (lapIter s Parity.blank) ⟨(A,1),m⟩ ↔
          OnGamma (lapIter s Parity.blank) ⟨(i,1),m.opposite⟩) := by
  obtain ⟨t, A, B, i, m, hf, hl, hc, ho⟩ := first_boundary_order u v hu hv huv h16 h hW L R hb
  obtain ⟨dA, dB, hlt, rA, rB⟩ := ranked_boundary_doubles u v hu hv huv h16 h hW L R hb A B i m hl ho
  have hsites : BoundarySite L R A m ∧ BoundarySite L R B m.opposite := by
    rcases hl with ⟨e1, e2, -, rfl⟩ | ⟨e1, e2, -, rfl⟩
    · exact ⟨Or.inl ⟨e1, rfl⟩, Or.inr ⟨e2, rfl⟩⟩
    · exact ⟨Or.inr ⟨e1, rfl⟩, Or.inl ⟨e2, rfl⟩⟩
  have lA := boundary_upper_links u v hu hv huv h16 h hW L R hb A m hsites.1 dA rA.1
  have lB := boundary_upper_links u v hu hv huv h16 h hW L R hb B m.opposite hsites.2 dB rB.1
  refine ⟨t, A, B, i, m, dA, dB, hf, hl, hc, ho, hlt, rA, rB, lA, lB, fun s hs hsv => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, -, -, -, hvis⟩ := hc
    exact (onGamma_cross (lapIter s Parity.blank) ⟨(i,0),Side.north⟩).trans (hvis s hs hsv).2.2
  · rcases hl with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(A,1),Side.east⟩).symm
    · exact (onGamma_cross (lapIter s Parity.blank) ⟨(A,1),Side.west⟩).symm

end TurmiteLean.Highways.PlateauSixteenLap
