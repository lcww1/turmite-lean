import TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero

/-!
# The forced visit in the profile (3, 0)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1, in the notation of
OneLevelYInterface.lean. The laps m, e, q are as in `OneLevelDoubles`, and (I, z) is a selected interface in the direction of
Y = `pairCell (otherBlock b)`. Put P = (I, 0), Z = (z, 0), H = (z, 1) and U = (I, 1). The side `linkSide I z` of Z towards P is
assumed to have weight 3 and the opposite side weight 0. Laps are absolute and lie in [u, v).

**Results.**
* `y_three_first_link`: P has north weight 7, and P and Z are not visited before q. H uses south exactly at q. At q both lower cells
  pair north with the link, and U uses south.
* `y_three_forced_visit`: e < q. Before q the four cells have just one visit, a single visit to U at e. It uses north and the side
  `linkSide I z`, starts from an odd symbol and exchanges the tile of U. At q both upper cells pair south with `linkSide I z`, and U
  has a double visit.

**Route.** Let f be the edge between H and U. At each of them K is the block pairing south with f, and G pairs south with the other
horizontal side, the free one. The outward weight of Y is zero, so a crossing at Y other than at e and q is a reflected loop. Hence
H uses its free side at most on e and q, and U uses its free side without south at most on e. If H were in G at q, f would be used
at most once and U would have at most five south uses, not seven. So H is in K at q and U has a double in G there. Before q neither
f nor H is used. An earlier use of f would require U to spend two K units to reach the start of G for its double at q.
A visit to H at e would lead H to G. If U had no visit before q it would be in G at u and v. The edge f is used at most twice
after q, allowing at most five of the six remaining south uses of U if it ends in G. So U is visited at e < q.

**Scope.** e < q is a conclusion, and no schedule is used. Only the rotors, and not the symbols, are compared at u and v. The results
are necessary conditions. It is not shown that the profile (3, 0) occurs, nor that it does not. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Units on the two upper cells

This section is arithmetic. A cell has a position whose residue modulo 4 is 0, 1 on K and 2, 3 on G. K pairs south with the shared
side f, and G pairs south with the free side. `past` is copied from the private declaration of this name in
YFourOrder.lean, which is not imported. `past_next` and the potential `tent` are adapted from `past_next` and `rise` in
TwoSouthSquare.lean. -/

/-- One lap: the position goes from p to p', and f, r, s, n are the uses of the shared side, the free side, south and north. -/
private def Lap (p p' f r s n : Nat) : Prop :=
  f ≤ 1 ∧ r ≤ 1 ∧ p' = p + f + r ∧ (f + r = 2 → p % 2 = 0) ∧
  ((p % 4 < 2 ∧ f = s ∧ r = n) ∨ (2 ≤ p % 4 ∧ r = s ∧ f = n))

/-- Zero up to the lap e and one after it. -/
private def past (e x : Nat) : Nat := (x-e) - (x-e-1)

private theorem past_next (e x : Nat) : (x = e ∧ past e x = 0 ∧ past e (x+1) = 1) ∨ (x ≠ e ∧ past e (x+1) = past e x) := by
  unfold past
  omega

private theorem past_values (e x : Nat) : (x ≤ e → past e x = 0) ∧ (e < x → past e x = 1) := by
  unfold past
  omega

/-- The potential 0, 1, 2, 1 at the positions 0, 1, 2, 3 modulo 4. -/
private def tent (x : Nat) : Nat := x % 4 - 2 * (x % 4 - 2)

private theorem tent_lap {p p' f r s n : Nat} (h : Lap p p' f r s n) :
    (f = s ∧ r = n ∧ tent p' = tent p + f + r ∧ p % 4 < 2) ∨ (r = s ∧ f = n ∧ tent p' + f + r = tent p ∧ 2 ≤ p % 4) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold tent
  omega

private theorem tent_close {p p' : Nat} (h : p' / 2 % 2 = p / 2 % 2) : tent p ≤ tent p' + 1 ∧ tent p' ≤ tent p + 1 := by
  unfold tent
  omega

/-- The units among the first x that lie in K, if the position 0 starts them, and those that lie in G. -/
private def unitsK (x : Nat) : Nat := 2 * (x / 4) + (x % 4 - (x % 4 - 2))

private def unitsG (x : Nat) : Nat := 2 * (x / 4) + (x % 4 - 2)

private theorem units_lap (x j : Nat) (hj : j ≤ 2) (h2 : j = 2 → x % 2 = 0) :
    (x % 4 < 2 → unitsK (x+j) = unitsK x + j ∧ unitsG (x+j) = unitsG x) ∧
    (2 ≤ x % 4 → unitsK (x+j) = unitsK x ∧ unitsG (x+j) = unitsG x + j) := by
  unfold unitsK unitsG
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega

private theorem units_end (x : Nat) (h : 2 ≤ x % 4) (hK : unitsK x ≤ 5) : unitsG x ≤ 3 := by
  unfold unitsK at hK
  unfold unitsG
  omega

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

/-- The two upper cells. H has position p and uses f, r, s, n. U has position w and uses f, R, S, N. F and C count f and S. H uses south
at q alone, and its free side at most on e and q. U uses its free side without south at most on e. Its south side is used seven times,
first at q. The block at v is that at u. If H is in K at q, U has a double in G there. North uses at e < q have odd positions. -/
private structure Units (u v e q : Nat) (p f r s n w R S N F C : Nat → Nat) : Prop where
  uq : u ≤ q
  qv : q < v
  lapH : ∀ t, u ≤ t → t < v → Lap (p t) (p (t+1)) (f t) (r t) (s t) (n t)
  lapU : ∀ t, u ≤ t → t < v → Lap (w t) (w (t+1)) (f t) (R t) (S t) (N t)
  stepF : ∀ t, F (t+1) = F t + f t
  stepC : ∀ t, C (t+1) = C t + S t
  south : ∀ t, u ≤ t → t < v → (s t = 1 ↔ t = q)
  freeH : ∀ t, u ≤ t → t < v → r t = 1 → t = e ∨ t = q
  freeU : ∀ t, u ≤ t → t < v → R t = 1 → S t = 1 ∨ t = e
  before : ∀ t, u ≤ t → t < q → S t = 0
  first : S q = 1
  seven : C v = C u + 7
  endH : p v / 2 % 2 = p u / 2 % 2
  endU : w v / 2 % 2 = w u / 2 % 2
  square : p q % 4 < 2 → 2 ≤ w q % 4 ∧ f q + R q = 2
  oddH : u ≤ e → e < q → n e = 1 → p e % 2 = 1
  oddU : u ≤ e → e < q → N e = 1 → w e % 2 = 1

section Units
variable {u v e q : Nat} {p f r s n w R S N F C : Nat → Nat} (H : Units u v e q p f r s n w R S N F C)
include H

/-- H is in K at q. Otherwise f is used at most once, and U has at most five south uses. -/
private theorem Units.shared : p q % 4 < 2 := by
  refine Classical.byContradiction fun hG => ?_
  have uq := H.uq
  have qv := H.qv
  have kH := along (fun t => tent (p t) + F t + past q t ≤ tent (p u) + F u + past e t) u v
    (by have := (past_values q u).1 uq; omega) (by
      intro t h1 h2 ih
      have l := tent_lap (H.lapH t h1 h2)
      have a := H.stepF t
      have b := H.south t h1 h2
      have c := H.freeH t h1 h2
      have d := past_next q t
      have d' := past_next e t
      have l1 := (H.lapH t h1 h2).2.1
      have g : t = q → 2 ≤ p t % 4 := fun g => by rw [g]; omega
      have s1 : s t ≤ 1 := by have := (H.lapH t h1 h2).1; omega
      show tent (p (t+1)) + F (t+1) + past q (t+1) ≤ _
      by_cases x : t = q <;> by_cases y : t = e <;> omega) v (by omega) (Nat.le_refl v)
  have kU := along (fun t => C t + tent (w t) + 3 * F u ≤ C u + tent (w u) + 3 * F t + past e t) u v (by omega) (by
      intro t h1 h2 ih
      have l := tent_lap (H.lapU t h1 h2)
      have a := H.stepF t
      have b := H.stepC t
      have c := H.freeU t h1 h2
      have d' := past_next e t
      have l1 := (H.lapU t h1 h2).2.1
      show C (t+1) + tent (w (t+1)) + 3 * F u ≤ _
      omega) v (by omega) (Nat.le_refl v)
  have eH := tent_close H.endH
  have eU := tent_close H.endU
  have := H.seven
  have p1 := (past_values q v).2 qv
  have p2 : past e v ≤ 1 := by unfold past; omega
  omega

/-- The shared side is not used before q. After such a use U would need two K units to reach the start of G for its double at q. -/
private theorem Units.quiet (a : Nat) (ha : u ≤ a) (haq : a < q) : f a = 0 := by
  have qv := H.qv
  have la := H.lapU a ha (by omega)
  have ba := H.before a ha haq
  obtain ⟨g, d⟩ := H.square H.shared
  have even := (H.lapU q H.uq qv).2.2.2.1 d
  refine Classical.byContradiction fun hf => ?_
  unfold Lap at la
  have k := along (fun t => w a < w t ∧ w t ≤ w a - w a % 4 + 4 + past e t) (a+1) q (by omega) (by
    intro t h1 h2 ih
    have l := H.lapU t (by omega) (by omega)
    have b := H.before t (by omega) h2
    have c := H.freeU t (by omega) (by omega)
    have d := past_next e t
    have d' : past e t ≤ 1 := by unfold past; omega
    unfold Lap at l
    show w a < w (t+1) ∧ w (t+1) ≤ w a - w a % 4 + 4 + past e (t+1)
    omega) q (by omega) (Nat.le_refl q)
  have d' : past e q ≤ 1 := by unfold past; omega
  omega

/-- H is not visited before q. A visit would be at e, from the second position of K, and would lead to G. -/
private theorem Units.free_quiet (a : Nat) (ha : u ≤ a) (haq : a < q) : r a = 0 := by
  have qv := H.qv
  refine Classical.byContradiction fun hr => ?_
  have la := H.lapH a ha (by omega)
  have sa := H.south a ha (by omega)
  have fa := H.quiet a ha haq
  have ea := H.freeH a ha (by omega)
  have g := H.shared
  unfold Lap at la
  have ae : a = e := by omega
  subst ae
  have o := H.oddH ha haq
  have k := along (fun t => p t = p a + 1) (a+1) q (by omega) (by
    intro t h1 h2 ih
    have l := H.lapH t (by omega) (by omega)
    have b := H.quiet t (by omega) h2
    have c := H.freeH t (by omega) (by omega)
    unfold Lap at l
    show p (t+1) = p a + 1
    omega) q (by omega) (Nat.le_refl q)
  omega

/-- After q the shared side is used at most twice. -/
private theorem Units.two_after : F v ≤ F (q+1) + 2 := by
  have uq := H.uq
  have qv := H.qv
  have lq := H.lapH q uq qv
  have sq := (H.south q uq qv).mpr rfl
  have g := H.shared
  unfold Lap at lq
  have k := along (fun t => F t ≤ F (q+1) + 2 ∧ (p t % 4 = 2 → F t ≤ F (q+1)) ∧ (p t % 4 = 3 → F t ≤ F (q+1) + 1) ∧
      (p t % 4 = 1 → past e t = 0 → F t ≤ F (q+1))) (q+1) v (by omega) (by
    intro t h1 h2 ih
    have l := H.lapH t (by omega) h2
    have a := H.stepF t
    have b := H.south t (by omega) h2
    have c := H.freeH t (by omega) h2
    have d := past_next e t
    have d' : past e t ≤ 1 := by unfold past; omega
    unfold Lap at l
    show F (t+1) ≤ F (q+1) + 2 ∧ (p (t+1) % 4 = 2 → F (t+1) ≤ F (q+1)) ∧ (p (t+1) % 4 = 3 → F (t+1) ≤ F (q+1) + 1) ∧
      (p (t+1) % 4 = 1 → past e (t+1) = 0 → F (t+1) ≤ F (q+1))
    clear lq sq g
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega) v (by omega) (Nat.le_refl v)
  exact k.1

/-- U is in K at v. It is in the first position of K after q, and has six more south uses. With at most two uses of f it has at most
five units in K. If it ended in G, these would be at most four, with at most three units in G, and so at most five south uses. -/
private theorem Units.not_closed : w v % 4 < 2 := by
  have uq := H.uq
  have qv := H.qv
  obtain ⟨g, d⟩ := H.square H.shared
  have lq := H.lapU q uq qv
  have two := H.two_after
  unfold Lap at lq
  have z : w (q+1) % 4 = 0 := by omega
  have c0 := along (fun t => C t = C u) u q rfl (fun t h1 h2 ih => by
    have := H.stepC t
    have := H.before t h1 h2
    show C (t+1) = C u
    omega) q uq (Nat.le_refl q)
  have c1 := H.stepC q
  have c2 := H.first
  have c3 := H.seven
  obtain ⟨x, hx, k1, k2⟩ := along (fun t => ∃ x, w t = w (q+1) + x ∧
      unitsK x + 2 * F (q+1) ≤ 2 * F t + past e t ∧
      C t + F (q+1) ≤ C (q+1) + F t + unitsG x) (q+1) v ⟨0, rfl, by show 0 + _ ≤ _; omega, by omega⟩ (by
    rintro t h1 h2 ⟨x, hx, k1, k2⟩
    have l := H.lapU t (by omega) h2
    have a := H.stepF t
    have b := H.stepC t
    have c := H.freeU t (by omega) h2
    have d := past_next e t
    unfold Lap at l
    obtain ⟨l1, l2, l3, l4, l5⟩ := l
    have hm : w t % 4 = x % 4 := by omega
    have hm' : w t % 2 = x % 2 := by omega
    rw [hm] at l5
    rw [hm'] at l4
    have y := units_lap x (f t + R t) (by omega) l4
    refine ⟨x + (f t + R t), by omega, ?_⟩
    clear z g c0 c1 c2 c3 lq two hm hm' hx l3 l4 d
    have d := past_next e t
    rcases l5 with ⟨l5, l6, -⟩ | ⟨l5, l6, -⟩
    · obtain ⟨y1, y2⟩ := y.1 l5
      constructor <;> omega
    · obtain ⟨y1, y2⟩ := y.2 l5
      constructor <;> omega) v (by omega) (Nat.le_refl v)
  have d' : past e v ≤ 1 := by unfold past; omega
  refine Classical.byContradiction fun hG => ?_
  have := units_end x (by omega) (by omega)
  omega

/-- U is visited before q, on the lap e and through its free side. -/
private theorem Units.visited : u ≤ e ∧ e < q ∧ R e = 1 := by
  have uq := H.uq
  have qv := H.qv
  refine Classical.byContradiction fun hno => ?_
  have k := along (fun t => w t = w u) u q rfl (fun t h1 h2 ih => by
    have l := H.lapU t h1 (by omega)
    have a := H.quiet t h1 h2
    have b := H.before t h1 h2
    have c := H.freeU t h1 (by omega)
    have c' : R t ≠ 1 := fun g => by
      have te : t = e := by omega
      subst te
      exact hno ⟨h1, h2, g⟩
    unfold Lap at l
    show w (t+1) = w u
    omega) q uq (Nat.le_refl q)
  have g := (H.square H.shared).1
  have x := H.not_closed
  have y := H.endU
  omega

/-- The visit at e starts in the second position of K and uses north. -/
private theorem Units.position : w e % 4 = 1 ∧ N e = 1 := by
  obtain ⟨h1, h2, h3⟩ := H.visited
  have l := H.lapU e h1 (Nat.lt_trans h2 H.qv)
  have b := H.before e h1 h2
  have o := H.oddU h1 h2
  unfold Lap at l
  omega

private theorem Units.only (t : Nat) (h1 : u ≤ t) (h2 : t < q) : R t = if t = e then 1 else 0 := by
  by_cases g : t = e
  · rw [ite_eq_left g, g]
    exact H.visited.2.2
  · rw [ite_eq_right g]
    have qv := H.qv
    have l := (H.lapU t h1 (by omega)).2.1
    have b := H.before t h1 h2
    have c := H.freeU t h1 (by omega)
    omega

end Units

/-! ## Weights and the free sides

The declarations of this section are copies of private declarations of these names. `odd_side_north` and `tile_const` are from
TwoParity.lean, `side_ne` and `upper_link` from TwoSouthSquare.lean, and the others from OneLevelFourZero.lean. Their column i is the
I of the header. -/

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

/-- If a side s of x is not used on the lap at t, the visits to x are the uses of the opposite side. -/
private theorem visits_of_unused (t : Nat) (x : Cell) (s : Side)
    (hs : ¬ OnGamma (lapIter t Parity.blank) ⟨x,s.opposite⟩) :
    visitCount (lapIter t Parity.blank) x ≤ 1 ∧
    (0 < visitCount (lapIter t Parity.blank) x ↔ OnGamma (lapIter t Parity.blank) ⟨x,s⟩) := by
  have k : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x s
  have z : ind t 0 ⟨x,s.opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr hs
  have l := ind_le_one t 0 ⟨x,s⟩
  refine ⟨by omega, fun g => (ind_one_iff t 0 ⟨x,s⟩).mp (by omega), fun g => ?_⟩
  have := (ind_one_iff t 0 ⟨x,s⟩).mpr g
  omega

/-- A horizontal side pairs with south, or it pairs with north. -/
private theorem mate_table : ∀ (T : Tile) (s : Side), (s = Side.east ∨ s = Side.west) →
    T.mate s = Side.south ∨ (T.mate s = Side.north ∧ T.mate Side.north = s) := by
  intro T s hs
  rcases hs with rfl | rfl <;> cases T <;> decide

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

/-- A horizontal side of odd weight in row zero is paired with north at u. If it were paired with south, whose label difference
is zero, its weight would be even. -/
private theorem odd_side_north (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (x : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west) (odd : edgeWeight u v ⟨(x,0),s⟩ % 2 = 1) :
    (tiling (lapIter u Parity.blank) (x,0)).mate s = Side.north ∧
    (tiling (lapIter u Parity.blank) (x,0)).mate Side.north = s := by
  rcases mate_table (tiling (lapIter u Parity.blank) (x,0)) s hs with e | e
  · have a : labelDifference u v ⟨(x,0),(tiling (lapIter u Parity.blank) (x,0)).mate s⟩ = labelDifference u v ⟨(x,0),s⟩ :=
      (labelDifference_admissible u v hu hv h).arc_constant ⟨(x,0),s⟩
    rw [e, delta_south u v hu hv h x] at a
    have := edgeWeight_even u v huv _ a.symm
    omega
  · exact e

/-- The tile of a cell without visits on the laps of [u, u + k) is the same at u + k as at u. -/
private theorem tile_const (u k : Nat) (x : Cell)
    (hz : ∀ j, j < k → visitCount (lapIter (u+j) Parity.blank) x = 0) :
    tiling (lapIter (u+k) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
  have e := symbol_const u x k hz
  show Tile.ofRotor (oddColour x) (rotorOf (lapIter (u+k) Parity.blank x)) =
    Tile.ofRotor (oddColour x) (rotorOf (lapIter u Parity.blank x))
  rw [e]

private theorem side_ne (m : Side) : m ≠ m.opposite := by cases m <;> decide

/-- The side f joins the two upper cells. -/
private theorem upper_link {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) (t : Nat) :
    ind t 0 ⟨(i,1),m.opposite⟩ = ind t 0 ⟨(z,1),m⟩ := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ind_cross t 0 ⟨(z,1),Side.east⟩
  · exact ind_cross t 0 ⟨(z,1),Side.west⟩

/-! ## The positions at a cell -/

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

/-- Equal rotors at the two ends give the same half of the cycle. -/
private theorem pos_closed (u v : Nat) (x : Cell) (l : Side)
    (h : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x)) :
    pos x l v / 2 % 2 = pos x l u / 2 % 2 := by
  have a := pos_block x l u
  have b := pos_block x l v
  rw [h] at b
  have c := a.symm.trans b
  omega

/-- If x first uses south on the odd lap q, a north use on an even lap e < q starts from an odd visit total. -/
private theorem north_odd (e q : Nat) (x : Cell) (heq : e < q) (pe : e % 2 = 0) (pq : q % 2 = 1)
    (hS : ∀ t, e ≤ t → t < q → ind t 0 ⟨x,Side.south⟩ = 0)
    (hq : ind q 0 ⟨x,Side.south⟩ = 1) (hN : ind e 0 ⟨x,Side.north⟩ = 1) : blankVisitTotal e x % 2 = 1 := by
  have k := along (fun t => countAt t ⟨x,Side.south⟩ = countAt e ⟨x,Side.south⟩) e q rfl (fun t h1 h2 ih => by
    have := countAt_step t ⟨x,Side.south⟩
    have := hS t h1 h2
    show countAt (t+1) _ = _
    omega) q (Nat.le_of_lt heq) (Nat.le_refl q)
  have a := countAt_mod_two_on_gamma q _ ((ind_one_iff q 0 _).mp hq)
  have b := countAt_mod_two_on_gamma e _ ((ind_one_iff e 0 _).mp hN)
  have c := blankVisitTotal_eq_north_add_south e x
  rw [← countAt_eq, ← countAt_eq] at c
  omega

/-! ## The profile (3, 0) -/

/-- **The first link lap.** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z) be a selected
interface with (I - z, 0) = Y and the weights 3 and 0. Then (I, 0) has north weight 7, and neither (I, 0) nor (z, 0) is visited on
[u, q). The south side of (z, 1) is used on [u, v) exactly at q. There both lower cells pair north with the link, and (I, 1) uses
south. The proof adapts the private `no_even_links_first_lap` in TwoParity.lean and part of `interior_two_or_four` in
OneLevelFourZero.lean. -/
theorem y_three_first_link (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    edgeWeight u v ⟨(I,0),Side.north⟩ = 7 ∧
    (∀ t, u ≤ t → t < q → visitCount (lapIter t Parity.blank) (I,0) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,0) = 0) ∧
    (∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q)) ∧
    (tiling (lapIter q Parity.blank) (I,0)).mate Side.north = (linkSide I z).opposite ∧
    (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = linkSide I z ∧
    OnGamma (lapIter q Parity.blank) ⟨(I,1),Side.south⟩ := by
  obtain ⟨large, hz, -, -, -, -, -, -, -, J1, -, -, -, -, -, laps⟩ :=
    eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, ⟨q1, q2, -⟩, -⟩ := ha
  have hle := Nat.le_of_lt huv
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hl : ∀ t, u ≤ t → t < v → (linkAlone I z t ↔ t = q) := fun t h1 h2 =>
    (laps t h1 h2).trans ⟨fun g => g.elim id fun k => absurd (hA.symm.trans k.2) (by decide), Or.inl⟩
  have link := lower_link hz
  have AI : edgeWeight u v ⟨(I,0),(linkSide I z).opposite⟩ = 3 := (weight_congr u v hle _ _ link).trans hA
  -- the north weight of (I, 0)
  have weight : edgeWeight u v ⟨(I,0),Side.north⟩ = 7 := by
    obtain ⟨b1, b2, b3⟩ := even_side_balance u v huv h I large.2.1 large.1
    have big := large.2.2
    rcases hm' with g | g <;> rw [g] at AI <;> omega
  have hS := fun t => even_south_zero t 0 I large.2.1 large.1
  have away := unused_of_zero u v _ hB
  have visI := fun t => visits_of_unused t (I,0) Side.north ((ind_zero_iff t 0 _).mp (hS t))
  have visZ := fun t (h1 : u ≤ t) (h2 : t < v) => visits_of_unused t (z,0) (linkSide I z) (away t h1 h2)
  -- a lap on which the link is used with north at (z, 0) is a link lap
  have alone_of : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.north⟩ → linkAlone I z t := by
    intro t h1 h2 g
    have n := (ind_one_iff t 0 ⟨(z,0),Side.north⟩).mpr g
    have ns := ind_ns t 0 (z,0)
    have one : vis t 0 (z,0) ≤ 1 := (visZ t h1 h2).1
    have pos : 0 < vis t 0 (z,0) := by omega
    exact ⟨(visZ t h1 h2).2.mp pos, (ind_zero_iff t 0 ⟨(z,0),Side.south⟩).mp (by omega)⟩
  have hq := (hl q q1 q2).mpr rfl
  -- the first visit to one of the two lower cells
  obtain ⟨k, k1, k2, k3⟩ := exists_first
    (fun k => 0 < visitCount (lapIter (u+k) Parity.blank) (I,0) ∨ 0 < visitCount (lapIter (u+k) Parity.blank) (z,0))
    (q-u) ⟨q-u, Nat.le_refl _, by
      rw [Nat.add_sub_cancel' q1]
      exact Or.inr ((visZ q q1 q2).2.mpr hq.1)⟩
  have before : ∀ j, j < k → visitCount (lapIter (u+j) Parity.blank) (I,0) = 0 ∧
      visitCount (lapIter (u+j) Parity.blank) (z,0) = 0 := by
    intro j hj
    have := k3 j hj
    omega
  have qu : u ≤ u + k := by omega
  have qv : u + k < v := by omega
  obtain ⟨pI, pI'⟩ := odd_side_north u v hu hv huv h I (linkSide I z).opposite hm' (congrArg (· % 2) AI)
  obtain ⟨pZ, pZ'⟩ := odd_side_north u v hu hv huv h z (linkSide I z) hm (congrArg (· % 2) hA)
  rw [← tile_const u k (I,0) fun j hj => (before j hj).1] at pI pI'
  rw [← tile_const u k (z,0) fun j hj => (before j hj).2] at pZ pZ'
  have nI := onGamma_mate (lapIter (u+k) Parity.blank) (I,0) (linkSide I z).opposite
  have nZ := onGamma_mate (lapIter (u+k) Parity.blank) (z,0) (linkSide I z)
  rw [pI] at nI
  rw [pZ] at nZ
  have used : OnGamma (lapIter (u+k) Parity.blank) ⟨(z,0),linkSide I z⟩ := by
    rcases k2 with g | g
    · exact (link _).mp (nI.mp ((visI _).2.mp g))
    · exact (visZ _ qu qv).2.mp g
  have hNZ := nZ.mpr used
  have first : u + k = q := (hl _ qu qv).mp (alone_of _ qu qv hNZ)
  rw [first] at pI' pZ' nI hNZ used
  refine ⟨weight, fun t h1 h2 => ?_, fun t h1 h2 => ⟨fun g => ?_, fun g => ?_⟩, pI', pZ', ?_⟩
  · have c := before (t-u) (by omega)
    rw [Nat.add_sub_cancel' h1] at c
    exact c
  · exact (hl t h1 h2).mp (alone_of t h1 h2 ((upper_south t z).mp g))
  · rw [g]
    exact (upper_south q z).mpr hNZ
  · exact (upper_south q I).mpr (nI.mpr ((link _).mpr used))

/-- **The forced visit.** Under the hypotheses of `y_three_first_link`, e < q. On [u, q) the only visit to the four cells (I, 0),
(z, 0), (z, 1) and (I, 1) is a single visit to (I, 1) at e. It uses north and the side `linkSide I z`, starts from an odd symbol of
the block pairing south with the edge to (z, 1), and exchanges the tile. At q both upper cells pair south with `linkSide I z`, and
(I, 1) has a double visit. The control of the free sides is adapted from `eight_equality_y_four_needs_away`. -/
theorem y_three_forced_visit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    e < q ∧ (∀ t, u ≤ t → t < q →
      visitCount (lapIter t Parity.blank) (I,0) = 0 ∧ visitCount (lapIter t Parity.blank) (z,0) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,1) = 0 ∧
      visitCount (lapIter t Parity.blank) (I,1) = (if t = e then 1 else 0)) ∧
    (tiling (lapIter e Parity.blank) (I,1)).mate Side.south = (linkSide I z).opposite ∧
    (lapIter e Parity.blank (I,1)).val % 2 = 1 ∧
    OnGamma (lapIter e Parity.blank) ⟨(I,1),Side.north⟩ ∧
    OnGamma (lapIter e Parity.blank) ⟨(I,1),linkSide I z⟩ ∧
    Exchanged (lapIter e Parity.blank) (I,1) ∧
    (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = linkSide I z ∧
    (tiling (lapIter q Parity.blank) (I,1)).mate Side.south = linkSide I z ∧
    visitCount (lapIter q Parity.blank) (I,1) = 2 := by
  obtain ⟨weight, quiet, southH, mI, mZ, southU⟩ :=
    y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, ⟨e1, e2, pe, -⟩, ⟨q1, q2, pq, -⟩, -, doubles⟩ := ha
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
  have opp : (linkSide I z).opposite.opposite = linkSide I z := by cases linkSide I z <;> rfl
  have hadj : (I = z+1 ∧ linkSide I z = Side.east) ∨ (I = z-1 ∧ linkSide I z = Side.west) := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩
    · exact Or.inl ⟨by omega, r⟩
    · exact Or.inr ⟨by omega, r⟩
  -- a crossing at Y that is not a reflected loop doubles the origin, so the free sides are controlled off e and q
  have free := fun t (h1 : u ≤ t) (h2 : t < v) (h3 : ¬ (t = e ∨ t = q)) =>
    free_sides_of_loop u v hu hv huv h I z hsel hfar t h1 h2 (unused_of_zero u v _ hB t h1 h2) fun hc => by
      rcases crossing_loop_or_double u v I z hsel hout' t h1 h2 hc with g | g
      · exact g
      · have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
        rw [dir] at hc'
        exact absurd ((doubles t h1 h2).2.2.2.2.mp ⟨g.2, hc'⟩) h3
  have use := fun t p => ind_one_iff t 0 p
  have beforeU : ∀ t, u ≤ t → t < q → ind t 0 ⟨(I,1),Side.south⟩ = 0 := fun t h1 h2 =>
    (ind_zero_iff t 0 _).mpr fun g => (visitCount_zero_iff _ _).mp (quiet t h1 h2).1 _ ((upper_south t I).mp g)
  have beforeH : ∀ t, u ≤ t → t < q → ind t 0 ⟨(z,1),Side.south⟩ = 0 := fun t h1 h2 =>
    (ind_zero_iff t 0 _).mpr fun g => by have := (southH t h1 (by omega)).mp g; omega
  have southq := (use q ⟨(z,1),Side.south⟩).mpr ((southH q q1 q2).mpr rfl)
  have firstU := (use q ⟨(I,1),Side.south⟩).mpr southU
  have shared := upper_link hadj
  have lapU := fun t => cell_lap t (I,1) (linkSide I z).opposite hm'
  rw [opp] at lapU
  have H : Units u v e q (pos (z,1) (linkSide I z)) (fun t => ind t 0 ⟨(z,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(z,1),(linkSide I z).opposite⟩) (fun t => ind t 0 ⟨(z,1),Side.south⟩)
      (fun t => ind t 0 ⟨(z,1),Side.north⟩) (pos (I,1) (linkSide I z).opposite) (fun t => ind t 0 ⟨(I,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(I,1),Side.south⟩) (fun t => ind t 0 ⟨(I,1),Side.north⟩)
      (fun t => countAt t ⟨(z,1),linkSide I z⟩) (fun t => countAt t ⟨(I,1),Side.south⟩) := {
    uq := q1
    qv := q2
    lapH := fun t _ _ => cell_lap t (z,1) _ hm
    lapU := fun t _ _ => shared t ▸ lapU t
    stepF := fun t => countAt_step t _
    stepC := fun t => countAt_step t _
    south := fun t h1 h2 => (use t _).trans (southH t h1 h2)
    freeH := fun t h1 h2 g => Classical.byContradiction fun n => (free t h1 h2 n).1 ((use t _).mp g)
    freeU := fun t h1 h2 g => by
      by_cases n : t = e ∨ t = q
      · rcases n with n | n
        · exact Or.inr n
        · exact Or.inl (n ▸ firstU)
      · exact Or.inl ((use t _).mpr ((free t h1 h2 n).2 ((use t _).mp g)))
    before := beforeU
    first := firstU
    seven := by
      have k := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(I,1),Side.south⟩
      rw [weight_congr u v (Nat.le_of_lt huv) _ _ fun t => upper_south t I, weight] at k
      exact k.symm
    endH := pos_closed u v _ _ (h.2.1 (z,1))
    endU := pos_closed u v _ _ (h.2.1 (I,1))
    square := fun g => by
      have mH : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = linkSide I z := by
        rcases south_partner q (z,1) _ hm with k | k
        · exact k.2
        · omega
      obtain ⟨k1, k2⟩ := upper_square_double q z I _ hadj mZ mI mH ((southH q q1 q2).mpr rfl) southU
      refine ⟨?_, ?_⟩
      · rcases south_partner q (I,1) _ hm' with k | k
        · exact absurd (k1.symm.trans k.2) (side_ne _)
        · exact k.1
      · have o : _ = visitCount (lapIter q Parity.blank) (I,1) := ind_opp q 0 (I,1) (linkSide I z)
        have := shared q
        show ind q 0 _ + ind q 0 _ = 2
        omega
    oddH := fun _ h2 g => (pos_parity _ _ _).trans
      (north_odd e q (z,1) h2 pe pq (fun t h1 h3 => beforeH t (by omega) h3) southq g)
    oddU := fun _ h2 g => (pos_parity _ _ _).trans
      (north_odd e q (I,1) h2 pe pq (fun t h1 h3 => beforeU t (by omega) h3) firstU g) }
  obtain ⟨-, eq, usedR⟩ := H.visited
  obtain ⟨place, usedN⟩ := H.position
  obtain ⟨gU, dU⟩ := H.square H.shared
  have visU : ∀ t, visitCount (lapIter t Parity.blank) (I,1) =
      ind t 0 ⟨(z,1),linkSide I z⟩ + ind t 0 ⟨(I,1),linkSide I z⟩ := fun t => by
    have o : _ = visitCount (lapIter t Parity.blank) (I,1) := ind_opp t 0 (I,1) (linkSide I z)
    have := shared t
    omega
  have only : ∀ t, u ≤ t → t < q → visitCount (lapIter t Parity.blank) (I,1) = (if t = e then 1 else 0) := fun t h1 h2 => by
    have k : ind t 0 ⟨(z,1),linkSide I z⟩ = 0 := H.quiet t h1 h2
    rw [visU, k, Nat.zero_add]
    exact H.only t h1 h2
  have odd : (lapIter e Parity.blank (I,1)).val % 2 = 1 := by
    have k := pos_parity (I,1) (linkSide I z).opposite e
    rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega
  have one : visitCount (lapIter e Parity.blank) (I,1) = 1 := (only e e1 eq).trans (ite_eq_left rfl)
  refine ⟨eq, fun t h1 h2 => ⟨(quiet t h1 h2).1, (quiet t h1 h2).2, ?_, only t h1 h2⟩, ?_, odd, (use e _).mp usedN,
    (use e _).mp usedR, (exchanged_single_iff _ _ one).mpr (Fin.ext odd), ?_, ?_, (visU q).trans dU⟩
  · have o : _ = visitCount (lapIter t Parity.blank) (z,1) := ind_opp t 0 (z,1) (linkSide I z)
    have k : ind t 0 ⟨(z,1),linkSide I z⟩ = 0 := H.quiet t h1 h2
    have k' : ind t 0 ⟨(z,1),(linkSide I z).opposite⟩ = 0 := H.free_quiet t h1 h2
    omega
  · rcases south_partner e (I,1) _ hm' with k | k
    · exact k.2
    · omega
  · rcases south_partner q (z,1) _ hm with k | k
    · exact k.2
    · have := H.shared
      omega
  · rcases south_partner q (I,1) _ hm' with k | k
    · omega
    · exact k.2.trans opp

end TurmiteLean.Highways.PlateauBoundary
