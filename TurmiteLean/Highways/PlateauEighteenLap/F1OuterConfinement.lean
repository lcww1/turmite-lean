import TurmiteLean.Highways.PlateauEighteenLap.F1NorthSeven

/-!
# For large T, active crossings lie on T’s ray and reach one column beyond the outermost large column

**Conditional scope.** The premises of `f1_large_outer_confinement` are exactly those of `f1_large_north_seven`: odd returns `u`
and `v` = u + 18 of the actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset E = 0, no
visit to V at E, some double visit to J in [u, v), u at the offset 5, and the extra assumption that T has north weight at least 7.
None of them is derived here. The conclusion is a necessary condition on such a hypothetical pair, for both physical orientations
b. It is not shown that such a pair occurs, or that none does. The value of r is not determined, the large columns are not claimed
to be contiguous, and no schedule of B and no separation is excluded. No stage is evaluated.

**Coordinates.** `rayCoord18 b` converts between the physical column and the signed distance from the origin, which is positive on
the ray of X, R and T: west for b = `left` and east for b = `right`. The same sign change converts both ways. On either ray
`pairSide b` is the side of increasing signed distance. Offsets k refer to `lap18 u p k`.

**Result.** There is one even r ≥ 4 such that the signed column r is the outermost large column on the ray of T, the column r + 1
has south uses exactly at the offsets 8, 9, 16, 17, and every active crossing of [u, v) has signed distance from 3 to r + 1.

**Argument.** The second crossing of row zero is at R at 2, 3, 10, 11 and at X at 0. The other offsets except 8, 9, 16, 17 have a
reflected loop, which misses every column at distance two or more. Let r be the greatest signed large column. The column r + 1 has
at least two south uses among the four open offsets. A large column on the opposite ray would require at least three other laps
among those four. This is impossible, so no large column and hence no active crossing lies on the opposite ray. The outward
side of r has weight at least three and by the corner test is used only on laps that cross at r + 1. By mirror pairing both pairs
8, 9 and 16, 17 cross there.

**Main dependencies.** `f1_large_crossings` for R, `F1LinksAt` for the loops and X, `outer_south_crossing` and
`even_column_dichotomy` for the weights, `signed_corner_test`, `lap18_south_pair` and `active_crossing_adjacent_large`. The weight
of T enters only as a lower bound; `f1_large_north_seven` is not used.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The signed distance from the origin along the ray of X, and also the physical column of a signed distance. -/
def rayCoord18 (b : Rotor) (i : Int) : Int := if b = .left then -i else i

private theorem ray_cases (b : Rotor) :
    (pairSide b = Side.west ∧ ∀ i, rayCoord18 b i = -i) ∨ (pairSide b = Side.east ∧ ∀ i, rayCoord18 b i = i) := by
  cases b
  · exact Or.inl ⟨rfl, fun _ => rfl⟩
  · exact Or.inr ⟨rfl, fun _ => rfl⟩

private theorem ray_ray (b : Rotor) (i : Int) : rayCoord18 b (rayCoord18 b i) = i := by
  rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, e]
  omega

/-! ## The greatest signed large column -/

/-- A nonempty set of integers that is bounded above has a greatest member. -/
private theorem greatest_exists (P : Int → Prop) (B : Int) (hB : ∀ i, P i → i ≤ B) (i₀ : Int) (h₀ : P i₀) :
    ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
  have key : ∀ (n : Nat) (j : Int), P j → B - j ≤ (n : Int) → ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
    intro n
    induction n with
    | zero => intro j hj hn; exact ⟨j, hj, fun i hi => by have := hB i hi; omega⟩
    | succ n ih =>
      intro j hj hn
      by_cases hex : ∃ i, P i ∧ j < i
      · obtain ⟨i, hi, hlt⟩ := hex
        exact ih i hi (by omega)
      · exact ⟨j, hj, fun i hi => Int.not_lt.mp fun hlt => hex ⟨i, hi, hlt⟩⟩
  exact key (B - i₀).toNat i₀ h₀ (by omega)

/-- Large columns lie in a bounded interval: a large cell has been visited by the return `v`. -/
private theorem large_bounded (u v : Nat) (huv : u < v) :
    ∃ B : Nat, ∀ i : Int, LargeColumn u v i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := hm.2.2
  cases hvis : visitedIter v Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero v (i,0) hvis .north).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.north⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

/-- The greatest signed large column on the ray of T, for a large T. -/
private theorem greatest_large (u v : Nat) (huv : u < v) (b : Rotor)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ r : Int, 4 ≤ r ∧ r % 2 = 0 ∧ LargeColumn u v (rayCoord18 b r) ∧
      (∀ i : Int, LargeColumn u v (rayCoord18 b i) → i ≤ r) ∧
      OuterLargeColumn u v (rayCoord18 b r) (rayCoord18 b (r+1)) := by
  obtain ⟨B, hB⟩ := large_bounded u v huv
  have h4 : LargeColumn u v (rayCoord18 b 4) := by
    cases b
    · exact ⟨by decide, by decide, ht⟩
    · exact ⟨by decide, by decide, ht⟩
  obtain ⟨r, hr, hmax⟩ := greatest_exists (fun i => LargeColumn u v (rayCoord18 b i)) B (fun i hi => by
    have k := hB _ hi
    rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k <;> omega) 4 h4
  have r4 := hmax 4 h4
  have ev := hr.2.1
  refine ⟨r, r4, ?_, hr, hmax, hr, ?_⟩
  · rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at ev <;> omega
  · have up : ∀ j, LargeColumn u v j → rayCoord18 b j ≤ r := fun j hj => hmax _ (by rwa [ray_ray])
    rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩
    · refine Or.inl ⟨by rw [e]; omega, by rw [e, e]; omega, fun j hj => ?_⟩
      have := up j hj
      rw [e] at this ⊢
      omega
    · refine Or.inr ⟨by rw [e]; omega, by rw [e, e], fun j hj => ?_⟩
      have := up j hj
      rw [e] at this ⊢
      exact this

/-! ## One lap in signed coordinates -/

/-- The second crossing of the lap at t has signed distance c. A horizontal side of an even column is used only if the corner test
allows it: the side `pairSide b` points away from the origin for i > 0 and towards it for i < 0. -/
private def RayLap (b : Rotor) (t : Nat) (c : Int) : Prop :=
  c % 2 = 1 ∧
  (∀ j : Int, OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b j,0),Side.south⟩ ↔ j = 0 ∨ j = c) ∧
  ∀ i : Int, i % 2 = 0 → i ≠ 0 → OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b i,0),pairSide b⟩ →
    (0 < i ∧ ¬ (0 < c ∧ c < i)) ∨ (i < 0 ∧ i < c ∧ c < 0)

private theorem ray_lap (b : Rotor) (t : Nat) : ∃ c, RayLap b t c := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  refine ⟨rayCoord18 b a, ?_, fun j => (hc _).trans ?_, fun i hi hne g => ?_⟩
  · rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega
  · rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, e] <;> omega
  · rcases ray_cases b with ⟨m, e⟩ | ⟨m, e⟩
    · rw [m, e] at g
      have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-i) (by omega) (by omega)).1 g
      unfold WestOK at k
      rw [e]
      omega
    · rw [m, e] at g
      have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc i hi hne).2 g
      unfold EastOK at k
      rw [e]
      omega

/-- The ports of a square loop lie in its two columns. -/
private theorem port_column {i j : Int} {q : LatticeHalfEdge} (hq : q ∈ squarePorts i j) : q.cell.1 = i ∨ q.cell.1 = i + 1 := by
  simp only [squarePorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- A reflected loop uses no side of a column at distance two or more. -/
private theorem loop_column_silent {t : Nat} (hl : WestLoopAt t ∨ EastLoopAt t) (x : Int) (hx : x ≤ -2 ∨ 2 ≤ x) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(x,0),s⟩ := by
  intro g
  rcases hl with w | e
  · have k : x = -1 ∨ x = -1 + 1 := port_column ((west_loop_ports_iff t w _).mp g)
    omega
  · have k : x = 0 ∨ x = 0 + 1 := port_column ((east_loop_ports_iff t e _).mp g)
    omega

/-! ## The offsets outside 8, 9, 16, 17 -/

/-- The four offsets whose crossing is not known from R, X and the loops. -/
private def OpenSlot (k : Nat) : Prop := k = 8 ∨ k = 9 ∨ k = 16 ∨ k = 17

/-- At every other offset the crossing is at signed distance 3 or 1, or there is a reflected loop with the crossing at distance
one on either ray. -/
private theorem closed_slot {u p : Nat} {b : Rotor} {slots : List Nat} (hl : F1LinksAt u p b 0 slots)
    (hR : F1Side18 u p (cellR18 b) Side.south [10,11,2,3]) {c : Nat → Int} (hray : ∀ k, RayLap b (lap18 u p k) (c k))
    (k : Nat) (hk : k < 18) (ho : ¬ OpenSlot k) :
    c k = 3 ∨ c k = 1 ∨
      ((c k = 1 ∨ c k = -1) ∧ (WestLoopAt (lap18 u p k) ∨ EastLoopAt (lap18 u p k))) := by
  obtain ⟨codd, csouth, -⟩ := hray k
  obtain ⟨-, -, -, -, -, x0, act, loops, -⟩ := hl.2 k hk
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, g⟩ | ⟨g, -⟩
    · exact g
    · exact absurd g (by decide)
  rw [tab] at act
  unfold OpenSlot at ho
  by_cases c3 : k ∈ [10,11,2,3]
  · have g := (hR k hk).mpr c3
    have e : cellR18 b = (rayCoord18 b 3,0) := by cases b <;> rfl
    rw [e] at g
    have := (csouth 3).mp g
    omega
  · by_cases c0 : k = 0
    · have g := (x0.mpr c0).1
      have e : pairCell b = (rayCoord18 b 1,0) := by cases b <;> rfl
      rw [e] at g
      have := (csouth 1).mp g
      omega
    · have na : ¬ ActiveLap (lap18 u p k) := fun g => by
        have := act.mp g
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this c3
        omega
      have far : ¬ (rayCoord18 b (c k) ≤ -3 ∨ 3 ≤ rayCoord18 b (c k)) := fun g =>
        na ⟨_, g, (csouth (c k)).mpr (Or.inr rfl)⟩
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at far <;> omega
      · have g := loops c0 na
        cases b
        · exact g
        · exact g.symm

/-- A weight carried by the four open offsets. -/
private theorem open_weight {u v p : Nat} (h18 : v = u + 18) (q : LatticeHalfEdge)
    (hz : ∀ k, k < 18 → ¬ OpenSlot k → ¬ OnGamma (lapIter (lap18 u p k) Parity.blank) q) :
    edgeWeight u v q = ind (lap18 u p 8) 0 q + ind (lap18 u p 9) 0 q + ind (lap18 u p 16) 0 q + ind (lap18 u p 17) 0 q := by
  have z : ∀ k, k < 18 → ¬ OpenSlot k → ind (lap18 u p k) 0 q = 0 := fun k hk ho => ind_unused18 (hz k hk ho)
  unfold OpenSlot at z
  rw [edgeWeight_slots u v p h18 q, slotSum_expand18]
  rw [z 0 (by decide) (by decide), z 1 (by decide) (by decide), z 2 (by decide) (by decide), z 3 (by decide) (by decide),
    z 4 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), z 7 (by decide) (by decide),
    z 10 (by decide) (by decide), z 11 (by decide) (by decide), z 12 (by decide) (by decide), z 13 (by decide) (by decide),
    z 14 (by decide) (by decide), z 15 (by decide) (by decide)]
  omega

/-- Two sides that are not used on a common lap share at most one use. -/
private theorem ind_disjoint {t : Nat} {q q' : LatticeHalfEdge}
    (h : OnGamma (lapIter t Parity.blank) q → ¬ OnGamma (lapIter t Parity.blank) q') : ind t 0 q + ind t 0 q' ≤ 1 := by
  have l := ind_le_one t 0 q
  have l' := ind_le_one t 0 q'
  by_cases g : OnGamma (lapIter t Parity.blank) q
  · have := ind_unused18 (h g)
    omega
  · have := ind_unused18 g
    omega

/-- The side `pairSide b` of a large column has weight at least three. -/
private theorem large_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (x : Int) (hx : LargeColumn u v x) : 3 ≤ edgeWeight u v ⟨(x,0),pairSide b⟩ := by
  obtain ⟨hne, hi, hn⟩ := hx
  rcases even_column_dichotomy u v hu hv huv h x hi hne with ⟨h1, -⟩ | ⟨-, hE, hW⟩
  · omega
  · cases b
    · exact hW
    · exact hE

/-! ## The confinement -/

/-- **Confinement for large T.** With the premises of `f1_large_north_seven` there is one even r ≥ 4 for which the signed column r
is the outermost large column on the ray of T, the column r + 1 is crossed exactly at the offsets 8, 9, 16, 17, and every active
crossing of [u, v) has signed distance from 3 to r + 1. The columns r and r + 1 are signed; the crossing a is physical. -/
theorem f1_large_outer_confinement (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ r : Int, 4 ≤ r ∧ r % 2 = 0 ∧
      OuterLargeColumn u v (rayCoord18 b r) (rayCoord18 b (r + 1)) ∧
      F1Side18 u p (rayCoord18 b (r + 1), 0) Side.south [8,9,16,17] ∧
      ∀ (t : Nat) (a : Int), u ≤ t → t < v → ActiveCrossing t a →
        3 ≤ rayCoord18 b a ∧ rayCoord18 b a ≤ r + 1 := by
  obtain ⟨-, -, hR, -⟩ := f1_large_crossings u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  obtain ⟨r, r4, rev, hlarge, hmax, houter⟩ := greatest_large u v huv b ht
  obtain ⟨c, hray⟩ := Classical.axiomOfChoice fun k => ray_lap b (lap18 u p k)
  have closed := closed_slot hl hR hray
  -- the uses of the column r + 1 lie at the open offsets
  have southW : ∀ k, OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(rayCoord18 b (r+1),0),Side.south⟩ ↔ c k = r + 1 :=
    fun k => ((hray k).2.1 (r+1)).trans (by omega)
  have closedW : ∀ k, k < 18 → ¬ OpenSlot k →
      ¬ OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(rayCoord18 b (r+1),0),Side.south⟩ := fun k hk ho g => by
    have e := (southW k).mp g
    have := closed k hk ho
    omega
  have weightW := (outer_south_crossing u v hu hv huv h _ _ houter).1
  rw [open_weight (p := p) h18 _ closedW] at weightW
  -- no large column on the opposite ray
  have oneRay : ∀ i : Int, LargeColumn u v (rayCoord18 b i) → 0 < i := by
    intro i hi
    have iev : i % 2 = 0 := by
      have k := hi.2.1
      rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k <;> omega
    have ine : i ≠ 0 := fun e => hi.1 (by
      rcases ray_cases b with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e', e]
      rfl)
    apply Classical.byContradiction
    intro hneg
    have use : ∀ k, OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(rayCoord18 b i,0),pairSide b⟩ → c k < 0 := fun k g => by
      have := (hray k).2.2 i iev ine g
      omega
    have w := large_side u v hu hv huv h b _ hi
    rw [open_weight (p := p) h18 _ fun k hk ho g => by
      have neg := use k g
      rcases closed k hk ho with e | e | ⟨-, e⟩
      · omega
      · omega
      · exact loop_column_silent e _ (by rcases ray_cases b with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] <;> omega) _ g] at w
    have dis := fun k => ind_disjoint (t := lap18 u p k) fun g g' => by
      have neg := use k g
      have := (southW k).mp g'
      omega
    have d8 := dis 8
    have d9 := dis 9
    have d16 := dis 16
    have d17 := dis 17
    omega
  -- every active crossing is adjacent to a large column
  have bounds : ∀ (t : Nat) (a : Int), u ≤ t → t < v → ActiveCrossing t a →
      3 ≤ rayCoord18 b a ∧ rayCoord18 b a ≤ r + 1 := by
    intro t a hut htv ha
    have far := ha.1
    have adj : ∀ x, LargeColumn u v x → 0 < rayCoord18 b x ∧ rayCoord18 b x ≤ r := fun x hx => by
      have hx' : LargeColumn u v (rayCoord18 b (rayCoord18 b x)) := by rwa [ray_ray]
      exact ⟨oneRay _ hx', hmax _ hx'⟩
    rcases active_crossing_adjacent_large u v hu hv huv h t hut htv a ha with g | g
    · have k := adj _ g
      rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k ⊢ <;> omega
    · have k := adj _ g
      rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at k ⊢ <;> omega
  -- the outward uses of the column r need a crossing at r + 1
  obtain ⟨-, win, -⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  have out : ∀ k, k < 18 → OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(rayCoord18 b r,0),pairSide b⟩ → c k = r + 1 := by
    intro k hk g
    obtain ⟨codd, csouth, test⟩ := hray k
    have t := test r rev (by omega) g
    by_cases ho : OpenSlot k
    · by_cases far : c k ≤ -3 ∨ 3 ≤ c k
      · have b1 := bounds _ (rayCoord18 b (c k)) (win k hk).1 (win k hk).2.1
          ⟨by rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega, (csouth (c k)).mpr (Or.inr rfl)⟩
        rw [ray_ray] at b1
        omega
      · -- the open offsets are active
        refine absurd ?_ far
        have act : ActiveLap (lap18 u p k) := (hl.2 k hk).2.2.2.2.2.2.1.mpr (Or.inl (by
          have tab : slots = [2,3,8,9,16,17] := hl.1.elim (fun g => g.2) fun g => absurd g.1 (by decide)
          rw [tab]
          rcases ho with rfl | rfl | rfl | rfl <;> decide))
        obtain ⟨a, ha⟩ := act
        have b1 := bounds _ a (win k hk).1 (win k hk).2.1 ha
        have e := (csouth (rayCoord18 b a)).mp (by rw [ray_ray]; exact ha.2)
        omega
    · rcases closed k hk ho with e | e | ⟨-, e⟩
      · omega
      · omega
      · exact absurd g (loop_column_silent e _ (by
          rcases ray_cases b with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] <;> omega) _)
  have weightE := large_side u v hu hv huv h b _ hlarge
  rw [open_weight (p := p) h18 _ fun k hk ho g => closedW k hk ho ((southW k).mpr (out k hk g))] at weightE
  -- each mirror pair of open offsets crosses at r + 1
  have both : ∀ j, j % 2 = 0 → j + 1 < 18 →
      1 ≤ ind (lap18 u p j) 0 ⟨(rayCoord18 b r,0),pairSide b⟩ + ind (lap18 u p (j+1)) 0 ⟨(rayCoord18 b r,0),pairSide b⟩ →
      c j = r + 1 ∧ c (j+1) = r + 1 := by
    intro j hj hj18 hone
    have pair := lap18_south_pair u v p h18 h hc.1 hc.2.2.1 j hj (rayCoord18 b (r+1))
    rw [southW, southW] at pair
    by_cases g : OnGamma (lapIter (lap18 u p j) Parity.blank) ⟨(rayCoord18 b r,0),pairSide b⟩
    · have e := out j (by omega) g
      exact ⟨e, pair.mp e⟩
    · have z := ind_unused18 g
      have l := ind_le_one (lap18 u p (j+1)) 0 ⟨(rayCoord18 b r,0),pairSide b⟩
      have e := out (j+1) hj18 (used_ind18 (by omega))
      exact ⟨pair.mpr e, e⟩
  have l8 := ind_le_one (lap18 u p 8) 0 ⟨(rayCoord18 b r,0),pairSide b⟩
  have l9 := ind_le_one (lap18 u p 9) 0 ⟨(rayCoord18 b r,0),pairSide b⟩
  have l16 := ind_le_one (lap18 u p 16) 0 ⟨(rayCoord18 b r,0),pairSide b⟩
  have l17 := ind_le_one (lap18 u p 17) 0 ⟨(rayCoord18 b r,0),pairSide b⟩
  have p8 := both 8 (by decide) (by decide) (by show 1 ≤ ind (lap18 u p 8) 0 _ + ind (lap18 u p 9) 0 _; omega)
  have p16 := both 16 (by decide) (by decide) (by show 1 ≤ ind (lap18 u p 16) 0 _ + ind (lap18 u p 17) 0 _; omega)
  refine ⟨r, r4, rev, houter, fun k hk => ⟨fun g => ?_, fun m => (southW k).mpr ?_⟩, bounds⟩
  · have ho : OpenSlot k := Classical.byContradiction fun ho => closedW k hk ho g
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact p8.1
    · exact p8.2
    · exact p16.1
    · exact p16.2

end TurmiteLean.Highways.PlateauEighteenLap
