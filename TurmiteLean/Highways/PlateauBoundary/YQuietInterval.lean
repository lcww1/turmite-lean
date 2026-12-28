import TurmiteLean.Highways.PlateauBoundary.YFourOrder
import TurmiteLean.Highways.PlateauBoundary.YThreeVisit

/-!
# The quiet laps between e and q

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1, in the notation of
OneLevelYInterface.lean. The laps m, e, q are as in `OneLevelDoubles`, and (I, z) is a selected interface in the direction of
Y = `pairCell (otherBlock b)`. Put P = (I, 0), Z = (z, 0), H = (z, 1) and U = (I, 1). Laps are absolute and lie in [u, v).

**Results.**
* `y_four_one_upper_interval`: if the sides of Z towards and away from P have weights 4 and 1, then e < q, H and U have double visits
  at e, H has a double visit at q, and neither is visited strictly between. At e both pair south with `linkSide I z`, and at q the
  cell U pairs south with the opposite side.
* `y_six_quiet_laps`: without an assumption on the weights, q = e + 7 < v, and none of the four cells is visited on the six laps
  strictly between e and q. At e the tile of U is exchanged and U uses north and `linkSide I z`. At q it uses south and the
  opposite side.
* `eight_equality_one_y_quiet`: laps and an interface with these properties exist for every such pair u < v.

**Route.** Let f be the edge between H and U. At each of them K is the block pairing south with f, and G pairs south with the other
horizontal side, the free one. Let the weights be 4 and 1. The side of Z away from P is not used before the lap w > q of
`y_four_one_visit_order`, so before q, except at e, H does not use its free side and U uses its free side only with south. Before e
the cell H also has no south use, so it moves only by single uses of f in G. There is at least one such use. Without it U could use
south at most twice before e, whereas the lower bound is four. If H were in G at e, its single visit would lead to K. Then f
would rest until q, leaving U unable to double from the start of G at q. So H, which came from G, is at the start of K at e,
and U has a double visit in G. Then U rests in K, so f and H rest too, and at q the reversed square gives H a double visit in G.
Hence H also has a double visit at e. In the profile (3, 0) the visits are those of `y_three_forced_visit`. The schedule gives q at
offset 7 from e, and e < q excludes the wrapped case.

**Scope.** The results are necessary conditions. It is not shown that such a pair u < v exists, nor that either profile occurs or
does not. These theorems give no full schedule of visits to H and U outside [e, q]. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Units on the two upper cells

This section is arithmetic. A cell has a position whose residue modulo 4 is 0, 1 on K and 2, 3 on G. `Lap` and `along` are copied from
the private declarations of these names in YThreeVisit.lean. -/

/-- One lap: the position goes from p to p', and f, r, s, n are the uses of the shared side, the free side, south and north. -/
private def Lap (p p' f r s n : Nat) : Prop :=
  f ≤ 1 ∧ r ≤ 1 ∧ p' = p + f + r ∧ (f + r = 2 → p % 2 = 0) ∧
  ((p % 4 < 2 ∧ f = s ∧ r = n) ∨ (2 ≤ p % 4 ∧ r = s ∧ f = n))

/-- Induction along the laps of [a, b]. -/
private theorem along (P : Nat → Prop) (a b : Nat) (h0 : P a) (hs : ∀ t, a ≤ t → t < b → P t → P (t+1)) :
    ∀ t, a ≤ t → t ≤ b → P t := by
  intro t
  induction t with
  | zero =>
    intro h1 _
    have e : a = 0 := by omega
    exact e ▸ h0
  | succ t ih =>
    intro h1 h2
    by_cases e : a = t+1
    · exact e ▸ h0
    · exact hs t (by omega) (by omega) (ih (by omega) (by omega))

/-- The two upper cells up to q. H has position p and uses f, r, s, n. U has position w and uses f, R, S, N. F and C count f and S.
Both use south at e, and U does not use it between e and q. Off e, H uses neither south nor its free side, and U uses its free side
only with south. The south side of U is used at least four times before e. At e and q the squares apply in both directions. -/
private structure Upper (u e q : Nat) (p f r s n w R S N F C : Nat → Nat) : Prop where
  ue : u ≤ e
  eq : e < q
  lapH : ∀ t, Lap (p t) (p (t+1)) (f t) (r t) (s t) (n t)
  lapU : ∀ t, Lap (w t) (w (t+1)) (f t) (R t) (S t) (N t)
  stepF : ∀ t, F (t+1) = F t + f t
  stepC : ∀ t, C (t+1) = C t + S t
  southH : ∀ t, u ≤ t → t < q → t ≠ e → s t = 0
  freeH : ∀ t, u ≤ t → t < q → t ≠ e → r t = 0
  freeU : ∀ t, u ≤ t → t < q → t ≠ e → R t = 1 → S t = 1
  between : ∀ t, e < t → t < q → S t = 0
  atH : s e = 1
  atU : S e = 1
  four : C u + 4 ≤ C e
  square : ∀ t, t = e ∨ t = q → p t % 4 < 2 → 2 ≤ w t % 4 ∧ f t + R t = 2
  square' : ∀ t, t = e ∨ t = q → w t % 4 < 2 → 2 ≤ p t % 4 ∧ f t + r t = 2

section Upper
variable {u e q : Nat} {p f r s n w R S N F C : Nat → Nat} (H : Upper u e q p f r s n w R S N F C)
include H

/-- Before e the shared side is used. Otherwise U would have at most two south uses, all in G. -/
private theorem Upper.used : F u < F e := by
  have ue := H.ue
  have eq := H.eq
  have k := along (fun t => F u ≤ F t ∧ (F t = F u → w u ≤ w t ∧ C t = C u + (w t - w u) ∧
      (w t = w u ∨ (2 ≤ w u % 4 ∧ w u % 4 + (w t - w u) ≤ 4)))) u e (by omega) (by
    intro t h1 h2 ih
    have l := H.lapU t
    have a := H.stepF t
    have b := H.stepC t
    have c := H.freeU t h1 (by omega) (by omega)
    unfold Lap at l
    show F u ≤ F (t+1) ∧ (F (t+1) = F u → w u ≤ w (t+1) ∧ C (t+1) = C u + (w (t+1) - w u) ∧
      (w (t+1) = w u ∨ (2 ≤ w u % 4 ∧ w u % 4 + (w (t+1) - w u) ≤ 4)))
    refine ⟨by omega, fun g => ?_⟩
    have ih' := ih.2 (by omega)
    omega) e ue (Nat.le_refl e)
  have := H.four
  omega

/-- At e, H is at the start of K or in the second position of G. It moves before e, and only by single uses of f in G. -/
private theorem Upper.start : p e % 4 = 0 ∨ p e % 4 = 3 := by
  have ue := H.ue
  have eq := H.eq
  have k := along (fun t => (F t = F u ∧ p t = p u) ∨
      (F u < F t ∧ 2 ≤ p u % 4 ∧ p t = p u + (F t - F u) ∧ p u % 4 + (F t - F u) ≤ 4)) u e (Or.inl ⟨rfl, rfl⟩) (by
    intro t h1 h2 ih
    have l := H.lapH t
    have a := H.stepF t
    have b := H.southH t h1 (by omega) (by omega)
    have c := H.freeH t h1 (by omega) (by omega)
    unfold Lap at l
    show (F (t+1) = F u ∧ p (t+1) = p u) ∨
      (F u < F (t+1) ∧ 2 ≤ p u % 4 ∧ p (t+1) = p u + (F (t+1) - F u) ∧ p u % 4 + (F (t+1) - F u) ≤ 4)
    omega) e ue (Nat.le_refl e)
  have := H.used
  omega

/-- If H or U is in K after e, both cells rest until q. -/
private theorem Upper.rest (h : p (e+1) % 4 < 2 ∨ w (e+1) % 4 < 2) :
    ∀ t, e+1 ≤ t → t ≤ q → p t = p (e+1) ∧ w t = w (e+1) := by
  have ue := H.ue
  exact along (fun t => p t = p (e+1) ∧ w t = w (e+1)) (e+1) q ⟨rfl, rfl⟩ (by
    intro t h1 h2 ih
    have l := H.lapH t
    have l' := H.lapU t
    have b := H.southH t (by omega) h2 (by omega)
    have c := H.freeH t (by omega) h2 (by omega)
    have d := H.freeU t (by omega) h2 (by omega)
    have g := H.between t (by omega) h2
    unfold Lap at l l'
    show p (t+1) = p (e+1) ∧ w (t+1) = w (e+1)
    omega)

/-- The positions and double visits at e and q, and the rest between them. -/
private theorem Upper.result : (p e % 4 = 0 ∧ f e + r e = 2) ∧ (w e % 4 = 2 ∧ f e + R e = 2) ∧
    (p q % 4 = 2 ∧ f q + r q = 2) ∧ w q % 4 = 0 ∧
    ∀ t, e < t → t < q → f t = 0 ∧ r t = 0 ∧ R t = 0 := by
  have eq := H.eq
  have l := H.lapH e
  have l' := H.lapU e
  have lq := H.lapH q
  have lq' := H.lapU q
  have a := H.atH
  have a' := H.atU
  have se := H.square e (Or.inl rfl)
  have sq := H.square q (Or.inr rfl)
  have sq' := H.square' q (Or.inr rfl)
  have st := H.start
  unfold Lap at l l' lq lq'
  have hK : p e % 4 = 0 := by
    refine Classical.byContradiction fun hG => ?_
    have k := H.rest (by omega) q eq (Nat.le_refl q)
    omega
  have se := se (by omega)
  have hw : w (e+1) % 4 = 0 := by omega
  have k := H.rest (by omega)
  have kq := k q eq (Nat.le_refl q)
  have sq' := sq' (by omega)
  refine ⟨by omega, by omega, by omega, by omega, fun t h1 h2 => ?_⟩
  have k1 := k t h1 (by omega)
  have k2 := k (t+1) (by omega) h2
  have m := (H.lapH t).2.2.1
  have m' := (H.lapU t).2.2.1
  omega

end Upper

/-! ## Weights, free sides and positions

The declarations of this section are copies of private declarations of these names in YThreeVisit.lean, which records their origins.
Their column i is the I of the header. -/

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- Half-edges used on the same laps have the same weight. -/
private theorem weight_congr (u v : Nat) (hle : u ≤ v) (p q : LatticeHalfEdge)
    (h : ∀ t, OnGamma (lapIter t Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) :
    edgeWeight u v p = edgeWeight u v q := by
  rw [edgeWeight_eq u v hle, edgeWeight_eq u v hle]
  have e : ∀ n, indSum u p n = indSum u q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show indSum u p n + ind u n p = indSum u q n + ind u n q
      have a := (ind_one_iff u n p).trans ((h (u+n)).trans (ind_one_iff u n q).symm)
      have b := ind_le_one u n p
      have c := ind_le_one u n q
      omega
  exact e _

private theorem upper_south (t : Nat) (x : Int) :
    OnGamma (lapIter t Parity.blank) ⟨(x,1),Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(x,0),Side.north⟩ :=
  (onGamma_cross (lapIter t Parity.blank) ⟨(x,1),Side.south⟩).symm

/-- A nonzero even column i without a north use has no horizontal use. A south use at z comes with a horizontal use. -/
private theorem lower_facts (t : Nat) (i z : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) := by
  have s := even_south_zero t 0 i hi hne
  have a := ind_ns t 0 (i,0)
  have b := ind_ew t 0 (i,0)
  have c := ind_ns t 0 (z,0)
  have d := ind_ew t 0 (z,0)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have k := (ind_zero_iff t 0 ⟨(i,0),Side.north⟩).mpr g
    exact ⟨(ind_zero_iff t 0 ⟨(i,0),Side.east⟩).mp (by omega), (ind_zero_iff t 0 ⟨(i,0),Side.west⟩).mp (by omega)⟩
  · have k := (ind_one_iff t 0 ⟨(z,0),Side.south⟩).mpr g
    have l := ind_le_one t 0 ⟨(z,0),Side.east⟩
    by_cases e : ind t 0 ⟨(z,0),Side.east⟩ = 1
    · exact Or.inl ((ind_one_iff t 0 ⟨(z,0),Side.east⟩).mp e)
    · have l' := ind_le_one t 0 ⟨(z,0),Side.west⟩
      exact Or.inr ((ind_one_iff t 0 ⟨(z,0),Side.west⟩).mp (by omega))

/-- The free sides for i = z + 1 on a lap whose crossing passes the corner test at z - 1, and at i unless it is z. -/
private theorem free_east (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z - 1 ≠ 0) (h2 : z + 1 ≠ 0) (e1 : EastOK a (z-1)) (e2 : EastOK a (z+1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.west⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.east⟩ → OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h1).2 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.west⟩).mpr g)
  · have f := lower_facts t (z+1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z+1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h2).2 e nE g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact nW ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mpr k)
      · exact hb k

/-- The free sides for i = z - 1. -/
private theorem free_west (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z + 1 ≠ 0) (h2 : z - 1 ≠ 0) (e1 : WestOK a (z+1)) (e2 : WestOK a (z-1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.east⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.west⟩ → OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h1).1 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.east⟩).mpr g)
  · have f := lower_facts t (z-1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z-1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h2).1 e nW g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact hb k
      · exact nE ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mpr k)

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west) := by
  intro T
  cases T <;> decide

/-- A lap crossing at 1 without the outward side of (1, 0) is a reflected loop or visits the origin twice in the block `left`. -/
private theorem east_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩) : EastLoopAt t ∨ blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact Or.inl ⟨r, e1⟩

/-- A lap crossing at -1 without the outward side of (-1, 0) is a reflected loop or visits the origin twice in the block
`right`. -/
private theorem west_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩) : WestLoopAt t ∨ blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨r, e1⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

private theorem ray_sign {k i : Int} (h : rayBlock k = rayBlock i) (hk : k ≠ 0) (hi : i ≠ 0) : k < 0 ↔ i < 0 := by
  by_cases a : k < 0 <;> by_cases b : i < 0
  · exact ⟨fun _ => b, fun _ => a⟩
  · rw [rayBlock_neg a, rayBlock_pos (by omega)] at h
    cases h
  · rw [rayBlock_pos (by omega), rayBlock_neg b] at h
    cases h
  · exact ⟨fun g => absurd g a, fun g => absurd g b⟩

/-- The corner tests at a selected interface. A crossing other than i - z passes the test at 2z - i, and at i unless it is z. Near
and outer ends are both covered, with large columns on one ray or on both. -/
private theorem selected_corner_tests (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (a : Int) (ha : a % 2 = 1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    (z = i-1 → a ≠ 1 → EastOK a (z-1) ∧ (EastOK a i ∨ a = z)) ∧
    (z = i+1 → a ≠ -1 → WestOK a (z+1) ∧ (WestOK a i ∨ a = z)) := by
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  unfold EastOK WestOK
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, hone⟩
  · have hi := hl.2.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∨ a ≤ z := by
        by_cases f : a ≤ -3
        · rcases adj (Or.inl f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∨ z ≤ a := by
        by_cases f : 3 ≤ a
        · rcases adj (Or.inr f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
  · have hi := hl.2.1
    have sign := fun k (l : LargeColumn u v k) => ray_sign (hone k l) l.1 hl.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∧ z ≤ a := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∧ a ≤ z := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega

/-- At a selected interface i is large and z is adjacent to it. -/
private theorem selected_geometry {u v : Nat} {i z : Int} (hsel : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · exact ⟨hl, by omega⟩
  · exact ⟨hl, by omega⟩

/-- The link joins (z, 0) and (i, 0). -/
private theorem lower_link {i z : Int} (hz : z = i-1 ∨ z = i+1) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨(i,0),(linkSide i z).opposite⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩ := by
  have x := onGamma_cross (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩
  have e : cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),(linkSide i z).opposite⟩ := by
    rcases link_cases i z hz with ⟨-, r, c⟩ | ⟨-, r, c⟩
    · rw [c, r]; rfl
    · rw [c, r]; rfl
  rw [e] at x
  exact x

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
include hu hv huv h hsel hfar

omit hu hv huv h hfar in
/-- If the outward weight at i - z is zero, a crossing there is a reflected loop or a double of the origin in the block
`rayBlock (z-i)`. -/
private theorem crossing_loop_or_double (hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z))) :
    (WestLoopAt t ∨ EastLoopAt t) ∨ blockDouble (0,0) (rayBlock (z-i)) t := by
  have out := unused_of_zero u v _ hout t ht htv
  rcases link_cases i z (selected_geometry hsel).2 with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [r, show i - z = 1 by omega] at out
    rw [show i - z = 1 by omega] at hc
    rw [show z - i = -1 by omega]
    exact (east_loop_or_double t hc out).imp_left Or.inr
  · rw [r, show i - z = -1 by omega] at out
    rw [show i - z = -1 by omega] at hc
    rw [show z - i = 1 by omega]
    exact (west_loop_or_double t hc out).imp_left Or.inl

/-- If a lap crossing at i - z is a reflected loop and the side of (z, 0) away from i is unused, then H does not use its free
side, and U uses its free side only together with south. -/
private theorem free_sides_of_loop (t : Nat) (ht : u ≤ t) (htv : t < v)
    (away : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide i z).opposite⟩)
    (hloop : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) → WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide i z).opposite⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,1),linkSide i z⟩ → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := by
  obtain ⟨hl, hz⟩ := selected_geometry hsel
  have hi := hl.2.1
  have hi0 := hl.1
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  by_cases ha : a = i - z
  · have g := hloop (ha ▸ hca)
    exact ⟨(visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (z,1) (Int.le_refl 1)) _,
      fun k => absurd k ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _)⟩
  have tests := selected_corner_tests u v hu hv huv h i z hsel hfar t ht htv a hodd hca
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · obtain ⟨e1, e2⟩ := tests.1 e (by omega)
    obtain rfl : i = z+1 := by omega
    rw [r] at away ⊢
    exact free_east t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away
  · obtain ⟨e1, e2⟩ := tests.2 e (by omega)
    obtain rfl : i = z-1 := by omega
    rw [r] at away ⊢
    exact free_west t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away

end Interface

/-- The two cases of the direction, with the physical side at Y. -/
private theorem direction_cases (b : Rotor) (I z : Int) (e : ((I-z, 0) : Cell) = pairCell (otherBlock b)) :
    (b = .left ∧ I - z = 1 ∧ linkSide I z = pairSide (otherBlock b)) ∨
    (b = .right ∧ I - z = -1 ∧ linkSide I z = pairSide (otherBlock b)) := by
  cases b
  · have e1 : I - z = 1 := congrArg Prod.fst e
    refine Or.inl ⟨rfl, e1, ?_⟩
    unfold linkSide
    rw [ite_eq_right (by omega)]
    rfl
  · have e1 : I - z = -1 := congrArg Prod.fst e
    refine Or.inr ⟨rfl, e1, ?_⟩
    unfold linkSide
    rw [ite_eq_left (by omega)]
    rfl

/-- The side f joins the two upper cells. -/
private theorem upper_link {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) (t : Nat) :
    ind t 0 ⟨(i,1),m.opposite⟩ = ind t 0 ⟨(z,1),m⟩ := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ind_cross t 0 ⟨(z,1),Side.east⟩
  · exact ind_cross t 0 ⟨(z,1),Side.west⟩

/-- The position of x on the lap at t: its visit total, shifted so that the residues 0 and 1 belong to the block pairing south
with l. -/
private noncomputable def pos (x : Cell) (l : Side) (t : Nat) : Nat :=
  blankVisitTotal t x + (if rS (oddColour x) l = .left then 0 else 2)

private theorem rotor_val : ∀ a : Symbol, (rotorOf a = .left ↔ a.val < 2) ∧ (rotorOf a = .right ↔ 2 ≤ a.val) := by decide

private theorem pos_block (x : Cell) (l : Side) (t : Nat) :
    rotorOf (lapIter t Parity.blank x) = rS (oddColour x) l ↔ pos x l t % 4 < 2 := by
  have k := rotor_val (lapIter t Parity.blank x)
  rw [blank_symbol_val_eq_visitTotal_mod_four] at k
  unfold pos
  cases rS (oddColour x) l
  · rw [ite_eq_left rfl]
    exact k.1
  · rw [ite_eq_right (by decide)]
    refine k.2.trans ?_
    omega

private theorem pos_parity (x : Cell) (l : Side) (t : Nat) : pos x l t % 2 = blankVisitTotal t x % 2 := by
  unfold pos
  split <;> omega

/-- The rotor decides the partner of south, and with it the horizontal side used as often as south. The table
and `cell_lap` below are adapted from the private `lap_profile` in TwoParity.lean and `upper_lap` in TwoSouthSquare.lean. -/
private theorem south_partner (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west) :
    (pos x l t % 4 < 2 ∧ (tiling (lapIter t Parity.blank) x).mate Side.south = l) ∨
    (2 ≤ pos x l t % 4 ∧ (tiling (lapIter t Parity.blank) x).mate Side.south = l.opposite) := by
  have table : ∀ (col : Bool) (r : Rotor) (l : Side), (l = Side.east ∨ l = Side.west) →
      (r = rS col l ∧ (Tile.ofRotor col r).mate Side.south = l) ∨
      (r ≠ rS col l ∧ (Tile.ofRotor col r).mate Side.south = l.opposite) := by
    intro col r l hl
    rcases hl with rfl | rfl <;> cases col <;> cases r <;> decide
  rcases table (oddColour x) (rotorOf (lapIter t Parity.blank x)) l hl with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨(pos_block x l t).mp a, b⟩
  · exact Or.inr ⟨Nat.le_of_not_lt fun g => a ((pos_block x l t).mpr g), b⟩

private theorem cell_lap (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west) :
    Lap (pos x l t) (pos x l (t+1)) (ind t 0 ⟨x,l⟩) (ind t 0 ⟨x,l.opposite⟩) (ind t 0 ⟨x,Side.south⟩) (ind t 0 ⟨x,Side.north⟩) := by
  have ho := ind_opp t 0 x l
  have ns := ind_ns t 0 x
  have hS : ind t 0 ⟨x,(tiling (lapIter t Parity.blank) x).mate Side.south⟩ = ind t 0 ⟨x,Side.south⟩ :=
    gammaIndicator_mate _ x Side.south
  have next : blankVisitTotal (t+1) x = blankVisitTotal t x + vis t 0 x := PlateauSixLap.blankVisitTotal_succ t x
  refine ⟨ind_le_one _ _ _, ind_le_one _ _ _, ?_, fun g => ?_, ?_⟩
  · unfold pos
    omega
  · have d : visitCount (lapIter t Parity.blank) x = 2 := ho.symm.trans g
    have k : (lapIter t Parity.blank x).val % 2 = 0 := congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t x d)
    rw [blank_symbol_val_eq_visitTotal_mod_four] at k
    rw [pos_parity]
    omega
  · rcases south_partner t x l hl with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b] at hS
      exact Or.inl ⟨a, hS, by omega⟩
    · rw [b] at hS
      exact Or.inr ⟨a, hS, by omega⟩

private theorem opposite_opposite (s : Side) : s.opposite.opposite = s := by cases s <;> rfl

private theorem north_table : ∀ (T : Tile) (l : Side), (l = Side.east ∨ l = Side.west) →
    T.mate Side.north = l ∨ T.mate Side.north = l.opposite := by
  intro T l hl
  rcases hl with rfl | rfl <;> cases T <;> decide

/-- If north is used and the horizontal side opposite to l is not, north pairs with l. -/
private theorem north_partner (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west)
    (hn : OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩) (ho : ¬ OnGamma (lapIter t Parity.blank) ⟨x,l.opposite⟩) :
    (tiling (lapIter t Parity.blank) x).mate Side.north = l := by
  rcases north_table (tiling (lapIter t Parity.blank) x) l hl with g | g
  · exact g
  · have k := onGamma_mate (lapIter t Parity.blank) x Side.north
    rw [g] at k
    exact absurd (k.mpr hn) ho

/-- A double visit uses every side. -/
private theorem double_uses (t : Nat) (x : Cell) (hd : visitCount (lapIter t Parity.blank) x = 2) (s : Side) :
    OnGamma (lapIter t Parity.blank) ⟨x,s⟩ := by
  have o : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x s
  have a := ind_le_one t 0 ⟨x,s⟩
  have b := ind_le_one t 0 ⟨x,s.opposite⟩
  exact (ind_one_iff t 0 ⟨x,s⟩).mp (by omega)

/-! ## The profile (4, 1) -/

/-- **The upper cells in the profile (4, 1).** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z)
be a selected interface in the direction of Y with the weights 4 and 1. Then e < q. At e both (I, 1) and (z, 1) have double visits
and pair south with `linkSide I z`. At q the cell (z, 1) has a double visit, and (I, 1) pairs south with the opposite side. Neither
cell is visited on a lap strictly between e and q. The control of the free sides is adapted from `y_three_forced_visit`. -/
theorem y_four_one_upper_interval (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) :
    e < q ∧
    visitCount (lapIter e Parity.blank) (I,1) = 2 ∧
    visitCount (lapIter e Parity.blank) (z,1) = 2 ∧
    visitCount (lapIter q Parity.blank) (z,1) = 2 ∧
    (tiling (lapIter e Parity.blank) (z,1)).mate Side.south = linkSide I z ∧
    (tiling (lapIter e Parity.blank) (I,1)).mate Side.south = linkSide I z ∧
    (tiling (lapIter q Parity.blank) (I,1)).mate Side.south = (linkSide I z).opposite ∧
    (∀ t, e < t → t < q → visitCount (lapIter t Parity.blank) (I,1) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,1) = 0) := by
  obtain ⟨r, w, -, -, -, eq, qw, w2, -, order⟩ := y_four_one_visit_order u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, four, quiet⟩ := y_four_one_lower_interval u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨large, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, ⟨e1, e2, -⟩, ⟨q1, q2, -⟩, -, doubles⟩ := ha
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  have hout' : edgeWeight u v ⟨(I-z,0),linkSide I z⟩ = 0 := by
    rw [dir, side]
    exact hout
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have opp := opposite_opposite (linkSide I z)
  have hadj : (I = z+1 ∧ linkSide I z = Side.east) ∨ (I = z-1 ∧ linkSide I z = Side.west) := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩
    · exact Or.inl ⟨by omega, r⟩
    · exact Or.inr ⟨by omega, r⟩
  have hadj' : (z = I+1 ∧ (linkSide I z).opposite = Side.east) ∨ (z = I-1 ∧ (linkSide I z).opposite = Side.west) := by
    rcases hadj with ⟨g, r⟩ | ⟨g, r⟩
    · exact Or.inr ⟨by omega, by rw [r]; rfl⟩
    · exact Or.inl ⟨by omega, by rw [r]; rfl⟩
  have use := fun t p => ind_one_iff t 0 p
  -- before the lap w the side of (z, 0) away from (I, 0) is not used
  have away : ∀ t, u ≤ t → t ≤ q → ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide I z).opposite⟩ := fun t h1 h2 g => by
    have := (order t h1 (by omega)).2.2.2.1.mp g
    omega
  have free := fun t (h1 : u ≤ t) (h2 : t < q) (h3 : t ≠ e) =>
    free_sides_of_loop u v hu hv huv h I z hsel hfar t h1 (by omega) (away t h1 (by omega)) fun hc => by
      rcases crossing_loop_or_double u v I z hsel hout' t h1 (by omega) hc with g | g
      · exact g
      · have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
        rw [dir] at hc'
        have := (doubles t h1 (by omega)).2.2.2.2.mp ⟨g.2, hc'⟩
        omega
  -- at e and q both lower cells pair north with the link
  have ends : ∀ t, t = e ∨ t = q → (tiling (lapIter t Parity.blank) (z,0)).mate Side.north = linkSide I z ∧
      (tiling (lapIter t Parity.blank) (I,0)).mate Side.north = (linkSide I z).opposite ∧
      OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ∧ OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩ := by
    intro t ht
    have h1 : u ≤ t := by omega
    have h2 : t ≤ q := by omega
    obtain ⟨-, -, o1, -, o2⟩ := order t h1 (by omega)
    have link := o1.mpr (by omega)
    have nZ := o2.mpr (by omega)
    have lI := (use t _).mpr ((lower_link hz t).mpr link)
    have s0 := even_south_zero t 0 I large.2.1 large.1
    have ns := ind_ns t 0 (I,0)
    have ew := ind_opp t 0 (I,0) (linkSide I z)
    have le := ind_le_one t 0 ⟨(I,0),Side.north⟩
    have nI : OnGamma (lapIter t Parity.blank) ⟨(I,0),Side.north⟩ := (use t _).mp (by omega)
    refine ⟨north_partner t (z,0) _ hm nZ (away t h1 h2), north_partner t (I,0) _ hm' nI ?_,
      (upper_south t z).mpr nZ, (upper_south t I).mpr nI⟩
    rw [opp]
    exact (ind_zero_iff t 0 _).mp (by omega)
  have shared := upper_link hadj
  have lapU := fun t => cell_lap t (I,1) (linkSide I z).opposite hm'
  rw [opp] at lapU
  have visH : ∀ t, ind t 0 ⟨(z,1),linkSide I z⟩ + ind t 0 ⟨(z,1),(linkSide I z).opposite⟩ =
      visitCount (lapIter t Parity.blank) (z,1) := fun t => ind_opp t 0 (z,1) (linkSide I z)
  have visU : ∀ t, ind t 0 ⟨(z,1),linkSide I z⟩ + ind t 0 ⟨(I,1),linkSide I z⟩ =
      visitCount (lapIter t Parity.blank) (I,1) := fun t => by
    have o : _ = visitCount (lapIter t Parity.blank) (I,1) := ind_opp t 0 (I,1) (linkSide I z)
    have := shared t
    omega
  have H : Upper u e q (pos (z,1) (linkSide I z)) (fun t => ind t 0 ⟨(z,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(z,1),(linkSide I z).opposite⟩) (fun t => ind t 0 ⟨(z,1),Side.south⟩)
      (fun t => ind t 0 ⟨(z,1),Side.north⟩) (pos (I,1) (linkSide I z).opposite) (fun t => ind t 0 ⟨(I,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(I,1),Side.south⟩) (fun t => ind t 0 ⟨(I,1),Side.north⟩)
      (fun t => countAt t ⟨(z,1),linkSide I z⟩) (fun t => countAt t ⟨(I,1),Side.south⟩) := {
    ue := e1
    eq := eq
    lapH := fun t => cell_lap t (z,1) _ hm
    lapU := fun t => shared t ▸ lapU t
    stepF := fun t => countAt_step t _
    stepC := fun t => countAt_step t _
    southH := fun t h1 h2 h3 => (ind_zero_iff t 0 _).mpr fun g => by
      have := (order t h1 (by omega)).2.2.2.2.mp ((upper_south t z).mp g)
      omega
    freeH := fun t h1 h2 h3 => (ind_zero_iff t 0 _).mpr (free t h1 h2 h3).1
    freeU := fun t h1 h2 h3 g => (use t _).mpr ((free t h1 h2 h3).2 ((use t _).mp g))
    between := fun t h1 h2 => (ind_zero_iff t 0 _).mpr fun g =>
      (visitCount_zero_iff _ _).mp (quiet t h1 h2).1 _ ((upper_south t I).mp g)
    atH := (use e _).mpr (ends e (Or.inl rfl)).2.2.1
    atU := (use e _).mpr (ends e (Or.inl rfl)).2.2.2
    four := by
      have k := countAt_add_edgeWeight e1 ⟨(I,1),Side.south⟩
      rw [weight_congr u e e1 _ _ fun t => upper_south t I] at k
      show countAt u _ + 4 ≤ countAt e _
      omega
    square := fun t ht g => by
      obtain ⟨mZ, mI, sH, sU⟩ := ends t ht
      have mH : (tiling (lapIter t Parity.blank) (z,1)).mate Side.south = linkSide I z := by
        rcases south_partner t (z,1) _ hm with k | k
        · exact k.2
        · omega
      obtain ⟨k1, k2⟩ := upper_square_double t z I _ hadj mZ mI mH sH sU
      refine ⟨?_, (visU t).trans k2⟩
      rcases south_partner t (I,1) _ hm' with k | k
      · exact absurd (k1.symm.trans k.2) (by cases linkSide I z <;> decide)
      · exact k.1
    square' := fun t ht g => by
      obtain ⟨mZ, mI, sH, sU⟩ := ends t ht
      have mU : (tiling (lapIter t Parity.blank) (I,1)).mate Side.south = (linkSide I z).opposite := by
        rcases south_partner t (I,1) _ hm' with k | k
        · exact k.2
        · omega
      obtain ⟨k1, k2⟩ := upper_square_double t I z _ hadj' mI (mZ.trans opp.symm) mU sU sH
      refine ⟨?_, (visH t).trans k2⟩
      rcases south_partner t (z,1) _ hm with k | k
      · exact absurd (k.2.symm.trans k1) (by cases linkSide I z <;> decide)
      · exact k.1 }
  obtain ⟨⟨pe, de⟩, ⟨we, de'⟩, ⟨-, dq⟩, wq, rest⟩ := H.result
  refine ⟨eq, (visU e).symm.trans de', (visH e).symm.trans de, (visH q).symm.trans dq, ?_, ?_, ?_, fun t h1 h2 => ?_⟩
  · rcases south_partner e (z,1) _ hm with k | k
    · exact k.2
    · omega
  · rcases south_partner e (I,1) _ hm' with k | k
    · omega
    · exact k.2.trans opp
  · rcases south_partner q (I,1) _ hm' with k | k
    · exact k.2
    · omega
  · obtain ⟨k1, k2, k3⟩ := rest t h1 h2
    have a := visU t
    have c := visH t
    omega

/-! ## Both profiles -/

/-- **The six quiet laps.** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z) be a selected
interface in the direction of Y. Then q = e + 7 < v, and none of (I, 0), (z, 0), (I, 1) and (z, 1) is visited on a lap strictly
between e and q. The tile of (I, 1) is exchanged at e, where the cell uses north and `linkSide I z`. At q it uses south and the
opposite side. -/
theorem y_six_quiet_laps (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z) :
    q = e + 7 ∧ e + 7 < v ∧
    (∀ t, e < t → t < q →
      visitCount (lapIter t Parity.blank) (I,0) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,0) = 0 ∧
      visitCount (lapIter t Parity.blank) (I,1) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,1) = 0) ∧
    Exchanged (lapIter e Parity.blank) (I,1) ∧
    OnGamma (lapIter e Parity.blank) ⟨(I,1),Side.north⟩ ∧
    OnGamma (lapIter e Parity.blank) ⟨(I,1),linkSide I z⟩ ∧
    OnGamma (lapIter q Parity.blank) ⟨(I,1),Side.south⟩ ∧
    OnGamma (lapIter q Parity.blank) ⟨(I,1),(linkSide I z).opposite⟩ := by
  obtain ⟨i, j, ho⟩ := eight_equality_outward_order u v hu hv huv h heq hs b m e q ha
  have offset : q = oneLevelLap u v e 7 := (eight_equality_forced_schedule u v hu hv huv h heq hs b m e q i j ha ho).1.1
  -- the wrapped case would give q < e
  have lap : e < q → q = e + 7 ∧ e + 7 < v := by
    intro g
    have e2 : e < v := ha.2.1.2.1
    unfold oneLevelLap at offset
    split at offset <;> omega
  rcases eight_equality_y_two_profiles u v hu hv huv h heq hs b m e q ha I z hy with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨eq, before, -, -, n, l, x, -, -, d⟩ := y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
    have e1 : u ≤ e := ha.2.1.1
    refine ⟨(lap eq).1, (lap eq).2, fun t h1 h2 => ?_, x, n, l, double_uses q _ d _, double_uses q _ d _⟩
    obtain ⟨k1, k2, k3, k4⟩ := before t (by omega) h2
    exact ⟨k1, k2, k4.trans (ite_eq_right (by omega)), k3⟩
  · obtain ⟨eq, dU, -, dH, -, -, mU, upper⟩ := y_four_one_upper_interval u v hu hv huv h heq hs b m e q ha I z hy hA hB
    obtain ⟨-, -, lower⟩ := y_four_one_lower_interval u v hu hv huv h heq hs b m e q ha I z hy hA hB
    have hz := (eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy).2.1
    have hadj : (I = z+1 ∧ linkSide I z = Side.east) ∨ (I = z-1 ∧ linkSide I z = Side.west) := by
      rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩
      · exact Or.inl ⟨by omega, r⟩
      · exact Or.inr ⟨by omega, r⟩
    -- at q the double visit to (z, 1) uses the shared side, which (I, 1) pairs with south
    have f : OnGamma (lapIter q Parity.blank) ⟨(I,1),(linkSide I z).opposite⟩ :=
      (ind_one_iff q 0 _).mp ((upper_link hadj q).trans ((ind_one_iff q 0 _).mpr (double_uses q _ dH _)))
    have s := onGamma_mate (lapIter q Parity.blank) (I,1) Side.south
    rw [mU] at s
    exact ⟨(lap eq).1, (lap eq).2, fun t h1 h2 =>
      ⟨(lower t h1 h2).1, (lower t h1 h2).2, (upper t h1 h2).1, (upper t h1 h2).2⟩,
      (exchanged_iff _ _).mpr (Or.inr dU), double_uses e _ dU _, double_uses e _ dU _, s.mp f, f⟩

/-- **Existence of the quiet laps at equality.** If v - u = 8V + 8 and s = 1, there are a block b, laps m, e and q and an interface
(I, z) with the allocation, the selection and the bounds of OneLevelYInterface.lean, and with the properties of `y_six_quiet_laps`.
These are necessary conditions, and it is not shown that such a pair u < v exists. -/
theorem eight_equality_one_y_quiet (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q : Nat, ∃ I z : Int,
      OneLevelDoubles u v b m e q ∧ SelectedOnY u v b I z ∧ OneLevelYBounds u v e q I z ∧
      q = e + 7 ∧ e + 7 < v ∧
      (∀ t, e < t → t < q →
        visitCount (lapIter t Parity.blank) (I,0) = 0 ∧
        visitCount (lapIter t Parity.blank) (z,0) = 0 ∧
        visitCount (lapIter t Parity.blank) (I,1) = 0 ∧
        visitCount (lapIter t Parity.blank) (z,1) = 0) ∧
      Exchanged (lapIter e Parity.blank) (I,1) ∧
      OnGamma (lapIter e Parity.blank) ⟨(I,1),Side.north⟩ ∧
      OnGamma (lapIter e Parity.blank) ⟨(I,1),linkSide I z⟩ ∧
      OnGamma (lapIter q Parity.blank) ⟨(I,1),Side.south⟩ ∧
      OnGamma (lapIter q Parity.blank) ⟨(I,1),(linkSide I z).opposite⟩ := by
  obtain ⟨b, m, e, q, I, z, ha, hy, bounds, -⟩ := eight_equality_one_y_two_profiles u v hu hv huv h heq hs
  exact ⟨b, m, e, q, I, z, ha, hy, bounds, y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy⟩

end TurmiteLean.Highways.PlateauBoundary
