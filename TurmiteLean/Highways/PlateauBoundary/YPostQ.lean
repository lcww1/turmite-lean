import TurmiteLean.Highways.PlateauBoundary.YEndpointApplications

/-!
# The schedule of H and U after q in the profile (3, 0)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. The side d = `linkSide I z` of
(z, 0) towards (I, 0) has weight 3 and the opposite side -d has weight 0. Put H = (z, 1) and U = (I, 1). Laps are absolute and lie in
[u, v). Both orientations d = east and d = west are covered, and both possible visit counts 1 and 2 of H at q.

**Results.**
* `y_three_post_q_free`: strictly after q, H does not use its free side -d, and U uses its free side d only together with south.
* `y_three_post_q_units`: H is single at q exactly if its symbol there is odd. After q both cells start from an even symbol, H in the
  block pairing south with its free side and U in the block pairing south with the shared edge. On [q+1, v) H has two units and U has
  eight, with weights 6, 6, 2, 2 on south, d, -d, north.
* `y_three_post_q_schedule`: strictly after q, U is visited on exactly six laps t₁ < ... < t₆, with counts 2, 1, 1, 2, 1, 1 and
  alternating parities, starting even. H is visited exactly at t₁ and t₄, once each. This also gives the south uses of (z, 2) and (I, 2)
  on all of [u, v).

**Route.** Let f be the edge between H and U. K is the block pairing south with f, and G pairs south with the free side. After q, H uses
neither south nor its free side, so in K it stays unvisited. If H started in K, f would not be used again and U could not leave the start
of K. So H starts at the beginning of G, and the equal rotors at u and v make it use f exactly twice. U has six south uses left, two uses
of f, and at most as many free uses as south uses, so between six and eight units. It starts at the beginning of K and ends in K, which
leaves eight. Then every lap uses the free side of U exactly if it uses south. The K units of U are therefore spent in doubles, which
exhaust f, and its G units are singles through south and the free side.

**Scope.** The tᵢ are the six visiting lap indices in increasing order. Consecutive differences are positive and odd. Adjacency is
not asserted. The endpoint hypothesis compares rotors at u and v without requiring equal symbols. The results are necessary
conditions. It is not shown that the profile (3, 0) occurs, nor that it does not.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- Six ordered laps t₁ < ... < t₆ strictly between q and v, of alternating parity with t₁ even, that carry all visits to H = (z, 1) and
U = (I, 1) after q. U uses both south and d = `linkSide I z` on all six laps. They lie on distinct arcs at the doubles t₁ and t₄ and form
a single arc at the other four visits. H has a single visit at t₁ and t₄, through `linkSide I z`. The last clause lists the south uses of
(z, 2) and (I, 2) on all of [u, v). There (z, 2) has the additional lap q exactly if H has a double visit at q. -/
def YPostQSchedule (u v e q : Nat) (I z : Int) (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) : Prop :=
  q < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₅ ∧ t₅ < t₆ ∧ t₆ < v ∧
  t₁ % 2 = 0 ∧ t₂ % 2 = 1 ∧ t₃ % 2 = 0 ∧ t₄ % 2 = 1 ∧ t₅ % 2 = 0 ∧ t₆ % 2 = 1 ∧
  (∀ t, q < t → t < v →
    visitCount (lapIter t Parity.blank) (z,1) = (if t = t₁ ∨ t = t₄ then 1 else 0) ∧
    visitCount (lapIter t Parity.blank) (I,1) =
      (if t = t₁ ∨ t = t₄ then 2 else if t = t₂ ∨ t = t₃ ∨ t = t₅ ∨ t = t₆ then 1 else 0) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,1),linkSide I z⟩ ↔ t = t₁ ∨ t = t₄) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩ ↔
      t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(I,1),linkSide I z⟩ ↔
      t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆)) ∧
  (∀ t, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) ⟨(z,2),Side.south⟩ ↔ t = t₁ ∨ t = t₄ ∨
      (t = q ∧ visitCount (lapIter q Parity.blank) (z,1) = 2)) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(I,2),Side.south⟩ ↔ t = e ∨ t = q ∨ t = t₁ ∨ t = t₄))

/-! ## Units on the two upper cells after q

This section is arithmetic. A cell has a position whose residue modulo 4 is 0, 1 on K and 2, 3 on G. `Lap`, `unitsK` and `along` are
copies of the private declarations of these names in YThreeVisit.lean, and `unitsK_lap` is the K part of `units_lap` there. -/

/-- One lap: the position goes from p to p', and f, r, s, n are the uses of the shared side, the free side, south and north. -/
private def Lap (p p' f r s n : Nat) : Prop :=
  f ≤ 1 ∧ r ≤ 1 ∧ p' = p + f + r ∧ (f + r = 2 → p % 2 = 0) ∧
  ((p % 4 < 2 ∧ f = s ∧ r = n) ∨ (2 ≤ p % 4 ∧ r = s ∧ f = n))

/-- The units among the first x that lie in K, if the position 0 starts them. -/
private def unitsK (x : Nat) : Nat := 2 * (x / 4) + (x % 4 - (x % 4 - 2))

private theorem unitsK_lap (x j : Nat) (hj : j ≤ 2) (h2 : j = 2 → x % 2 = 0) :
    (x % 4 < 2 → unitsK (x+j) = unitsK x + j) ∧ (2 ≤ x % 4 → unitsK (x+j) = unitsK x) := by
  unfold unitsK
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega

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

/-- A potential that does not decrease along [a, v] and does not end above its start is constant. -/
private theorem flat (g : Nat → Int) (a v : Nat) (mono : ∀ t, a ≤ t → t < v → g t ≤ g (t+1)) (hv : g v ≤ g a)
    (t : Nat) (h1 : a ≤ t) (h2 : t ≤ v) : g t = g a := by
  have up := along (fun s => g a ≤ g s) a t (Int.le_refl _)
    (fun s k1 k2 ih => Int.le_trans ih (mono s k1 (by omega))) t h1 (Nat.le_refl t)
  have down := along (fun s => g t ≤ g s) t v (Int.le_refl _)
    (fun s k1 k2 ih => Int.le_trans ih (mono s (by omega) k2)) v h2 (Nat.le_refl v)
  exact Int.le_antisymm (Int.le_trans down hv) up

/-- The last lap of the first run of the value c. -/
private theorem leave (w : Nat → Nat) (c v : Nat) : ∀ n a, v = a + n → w a = c → w v ≠ c →
    ∃ t, a ≤ t ∧ t < v ∧ (∀ s, a ≤ s → s ≤ t → w s = c) ∧ w (t+1) ≠ c := by
  intro n
  induction n with
  | zero =>
    intro a e h1 h2
    exact absurd ((congrArg w e).trans h1) h2
  | succ n ih =>
    intro a e h1 h2
    by_cases g : w (a+1) = c
    · obtain ⟨t, k1, k2, k3, k4⟩ := ih (a+1) (by omega) g h2
      refine ⟨t, by omega, k2, fun s l1 l2 => ?_, k4⟩
      by_cases l : s = a
      · exact l ▸ h1
      · exact k3 s (by omega) l2
    · refine ⟨a, Nat.le_refl a, by omega, fun s l1 l2 => ?_, g⟩
      rw [Nat.le_antisymm l2 l1]
      exact h1

/-- The two upper cells on [a, v), where a = q+1. H has position p and uses f, r, s, n. U has position w and uses f, R, S, N. F and C
count f and S. H uses neither south nor its free side, and U uses its free side only with south. U has six south uses. H starts in the
second position of K or at the start of G, U at the start of K, and both end in K. -/
private structure After (a v : Nat) (p f r s n w R S N F C : Nat → Nat) : Prop where
  av : a ≤ v
  lapH : ∀ t, a ≤ t → t < v → Lap (p t) (p (t+1)) (f t) (r t) (s t) (n t)
  lapU : ∀ t, a ≤ t → t < v → Lap (w t) (w (t+1)) (f t) (R t) (S t) (N t)
  stepF : ∀ t, F (t+1) = F t + f t
  stepC : ∀ t, C (t+1) = C t + S t
  south : ∀ t, a ≤ t → t < v → s t = 0
  freeH : ∀ t, a ≤ t → t < v → r t = 0
  freeU : ∀ t, a ≤ t → t < v → R t = 1 → S t = 1
  six : C v = C a + 6
  startH : p a % 4 = 1 ∨ p a % 4 = 2
  startU : w a % 4 = 0
  endH : p v % 4 < 2
  endU : w v % 4 < 2

section After
variable {a v : Nat} {p f r s n w R S N F C : Nat → Nat} (H : After a v p f r s n w R S N F C)
include H

/-- H starts in G. Otherwise it is not visited again, f is not used, and U stays at the start of K without south uses. -/
private theorem After.start : p a % 4 = 2 := by
  refine Classical.byContradiction fun hG => ?_
  have sH := H.startH
  have sU := H.startU
  have k := along (fun t => p t = p a ∧ w t = w a ∧ C t = C a) a v ⟨rfl, rfl, rfl⟩ (by
    rintro t h1 h2 ⟨i1, i2, i3⟩
    have l := H.lapH t h1 h2
    have l' := H.lapU t h1 h2
    have c := H.stepC t
    have d := H.south t h1 h2
    have d' := H.freeH t h1 h2
    have d'' := H.freeU t h1 h2
    unfold Lap at l l'
    show p (t+1) = p a ∧ w (t+1) = w a ∧ C (t+1) = C a
    omega) v H.av (Nat.le_refl v)
  have := H.six
  omega

/-- H spends exactly the two units of G. -/
private theorem After.two : F v = F a + 2 ∧ p v = p a + 2 := by
  have sH := H.start
  have k := along (fun t => p t + F a = p a + F t ∧ F a ≤ F t ∧ F t ≤ F a + 2) a v (by omega) (by
    rintro t h1 h2 ⟨i1, i2, i3⟩
    have l := H.lapH t h1 h2
    have c := H.stepF t
    have d := H.south t h1 h2
    have d' := H.freeH t h1 h2
    unfold Lap at l
    show p (t+1) + F a = p a + F (t+1) ∧ F a ≤ F (t+1) ∧ F (t+1) ≤ F a + 2
    omega) v H.av (Nat.le_refl v)
  have := H.endH
  omega

/-- U has at least six units and at most eight, and the residues at the ends leave eight. -/
private theorem After.eight : w v = w a + 8 := by
  have k := along (fun t => C t + w a ≤ w t + C a ∧ w t + C a + F a ≤ w a + C t + F t) a v (by omega) (by
    rintro t h1 h2 ⟨i1, i2⟩
    have l := H.lapU t h1 h2
    have c := H.stepF t
    have c' := H.stepC t
    have d := H.freeU t h1 h2
    unfold Lap at l
    show C (t+1) + w a ≤ w (t+1) + C a ∧ w (t+1) + C a + F a ≤ w a + C (t+1) + F (t+1)
    omega) v H.av (Nat.le_refl v)
  have := H.two
  have := H.six
  have := H.startU
  have := H.endU
  omega

/-- Equality in the unit count: the free side is used as often as south up to every lap. -/
private theorem After.balance (t : Nat) (h1 : a ≤ t) (h2 : t ≤ v) : C t + F t + w a = C a + F a + w t := by
  have k := flat (fun t => (C t : Int) + F t - w t) a v (by
    intro t h1 h2
    have l := H.lapU t h1 h2
    have c := H.stepF t
    have c' := H.stepC t
    have d := H.freeU t h1 h2
    unfold Lap at l
    show (C t : Int) + F t - w t ≤ (C (t+1) : Int) + F (t+1) - w (t+1)
    omega) (by
    have := H.two
    have := H.six
    have := H.eight
    show (C v : Int) + F v - w v ≤ (C a : Int) + F a - w a
    omega) t h1 h2
  have k' : (C t : Int) + F t - w t = (C a : Int) + F a - w a := k
  omega

private theorem After.free_eq (t : Nat) (h1 : a ≤ t) (h2 : t < v) : R t = S t := by
  have k := H.balance t h1 (by omega)
  have k' := H.balance (t+1) (by omega) h2
  have l := H.lapU t h1 h2
  have c := H.stepF t
  have c' := H.stepC t
  unfold Lap at l
  omega

/-- The K units are spent in doubles, which exhaust f. -/
private theorem After.exhaust (t : Nat) (h1 : a ≤ t) (h2 : t ≤ v) : 2 * F t + unitsK (w a) = 2 * F a + unitsK (w t) := by
  have k := flat (fun t => 2 * (F t : Int) - unitsK (w t)) a v (by
    intro t h1 h2
    have l := H.lapU t h1 h2
    have c := H.stepF t
    have d := H.free_eq t h1 h2
    obtain ⟨l1, l2, l3, l4, l5⟩ := l
    have y := unitsK_lap (w t) (f t + R t) (by omega) l4
    show 2 * (F t : Int) - unitsK (w t) ≤ 2 * (F (t+1) : Int) - unitsK (w (t+1))
    rw [l3, Nat.add_assoc]
    rcases l5 with ⟨l5, l6, -⟩ | ⟨l5, -, -⟩
    · have := y.1 l5
      omega
    · have := y.2 l5
      omega) (by
    have := H.two
    have := H.eight
    have := H.startU
    have e : unitsK (w v) = unitsK (w a) + 4 := by
      unfold unitsK
      omega
    show 2 * (F v : Int) - unitsK (w v) ≤ 2 * (F a : Int) - unitsK (w a)
    omega) t h1 h2
  have k' : 2 * (F t : Int) - unitsK (w t) = 2 * (F a : Int) - unitsK (w a) := k
  omega

/-- A lap of U is quiet, a double in K, or a single in G through south and the free side. -/
private theorem After.step (t : Nat) (h1 : a ≤ t) (h2 : t < v) : S t ≤ 1 ∧ R t = S t ∧ N t = f t ∧
    ((w t % 4 < 2 ∧ f t = S t ∧ w (t+1) = w t + 2 * S t) ∨ (2 ≤ w t % 4 ∧ f t = 0 ∧ w (t+1) = w t + S t)) := by
  have d := H.free_eq t h1 h2
  have c := H.stepF t
  have k := H.exhaust t h1 (by omega)
  have k' := H.exhaust (t+1) (by omega) h2
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lapU t h1 h2
  have y := unitsK_lap (w t) (f t + R t) (by omega) l4
  rw [l3, Nat.add_assoc] at k'
  rcases l5 with ⟨l5, l6, l7⟩ | ⟨l5, l6, l7⟩
  · exact ⟨by omega, d, by omega, Or.inl ⟨l5, l6, by omega⟩⟩
  · have := y.2 l5
    exact ⟨by omega, d, l7.symm, Or.inr ⟨l5, by omega, by omega⟩⟩

/-- The south count is determined by the position. -/
private theorem After.count (t c d : Nat) (h1 : a ≤ t) (h2 : t < v) (hw : w t = w a + c) (hd : 2 * d + unitsK c = 2 * c) :
    C t = C a + d := by
  have k := H.balance t h1 (by omega)
  have k' := H.exhaust t h1 (by omega)
  have sU := H.startU
  have e : unitsK (w a + c) = unitsK (w a) + unitsK c := by
    unfold unitsK
    omega
  rw [hw] at k k'
  omega

/-- The last lap at a position c units after the start: a double if c is at the start of K, and a single if c is in G. -/
private theorem After.active (t c : Nat) (h1 : a ≤ t) (h2 : t < v) (hw : w t = w a + c) (hn : w (t+1) ≠ w a + c) :
    (c % 4 = 0 → S t = 1 ∧ f t = 1) ∧ (2 ≤ c % 4 → S t = 1 ∧ f t = 0) := by
  have st := H.step t h1 h2
  have sU := H.startU
  omega

private theorem After.idle (t : Nat) (h1 : a ≤ t) (h2 : t < v) (hw : w (t+1) = w t) : S t = 0 ∧ f t = 0 := by
  have st := H.step t h1 h2
  omega

/-- The six visiting laps of U are D, S, S, D, S, S, where D is a double with a use of f and S is a single without it. -/
private theorem After.ranks : ∃ t₁ t₂ t₃ t₄ t₅ t₆ : Nat,
    a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₅ ∧ t₅ < t₆ ∧ t₆ < v ∧
    (C t₁ = C a ∧ C t₂ = C a + 1 ∧ C t₃ = C a + 2 ∧ C t₄ = C a + 3 ∧ C t₅ = C a + 4 ∧ C t₆ = C a + 5) ∧
    ∀ t, a ≤ t → t < v → S t ≤ 1 ∧ R t = S t ∧ N t = f t ∧ f t ≤ 1 ∧ (f t = 1 ↔ t = t₁ ∨ t = t₄) ∧
      (S t = 1 ↔ t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆) := by
  have av := H.av
  have sU := H.startU
  have top := H.eight
  obtain ⟨t₁, a1, b1, c1, d1⟩ := leave w (w a) v (v-a) a (by omega) rfl (by omega)
  have w1 := c1 t₁ a1 (Nat.le_refl _)
  have s1 := H.step t₁ a1 b1
  obtain ⟨t₂, a2, b2, c2, d2⟩ := leave w (w a + 2) v (v-(t₁+1)) (t₁+1) (by omega) (by omega) (by omega)
  have w2 := c2 t₂ a2 (Nat.le_refl _)
  have s2 := H.step t₂ (by omega) b2
  obtain ⟨t₃, a3, b3, c3, d3⟩ := leave w (w a + 3) v (v-(t₂+1)) (t₂+1) (by omega) (by omega) (by omega)
  have w3 := c3 t₃ a3 (Nat.le_refl _)
  have s3 := H.step t₃ (by omega) b3
  obtain ⟨t₄, a4, b4, c4, d4⟩ := leave w (w a + 4) v (v-(t₃+1)) (t₃+1) (by omega) (by omega) (by omega)
  have w4 := c4 t₄ a4 (Nat.le_refl _)
  have s4 := H.step t₄ (by omega) b4
  obtain ⟨t₅, a5, b5, c5, d5⟩ := leave w (w a + 6) v (v-(t₄+1)) (t₄+1) (by omega) (by omega) (by omega)
  have w5 := c5 t₅ a5 (Nat.le_refl _)
  have s5 := H.step t₅ (by omega) b5
  obtain ⟨t₆, a6, b6, c6, d6⟩ := leave w (w a + 7) v (v-(t₅+1)) (t₅+1) (by omega) (by omega) (by omega)
  have w6 := c6 t₆ a6 (Nat.le_refl _)
  have s6 := H.step t₆ (by omega) b6
  have mono : ∀ m n, a ≤ m → m ≤ n → n ≤ v → w m ≤ w n := fun m n h1 h2 h3 =>
    along (fun t => w m ≤ w t) m n (Nat.le_refl _) (fun t k1 k2 ih => by
      have := H.step t (by omega) (by omega)
      show w m ≤ w (t+1)
      omega) n h2 (Nat.le_refl n)
  have c7 : ∀ t, t₆+1 ≤ t → t ≤ v → w t = w a + 8 := fun t h1 h2 => by
    have := mono (t₆+1) t (by omega) h1 h2
    have := mono t v (by omega) h2 (Nat.le_refl v)
    omega
  refine ⟨t₁, t₂, t₃, t₄, t₅, t₆, a1, a2, a3, a4, a5, a6, b6, ?_, fun t h1 h2 => ?_⟩
  · exact ⟨H.count t₁ 0 0 a1 b1 w1 (by decide), H.count t₂ 2 1 (by omega) b2 w2 (by decide),
      H.count t₃ 3 2 (by omega) b3 w3 (by decide), H.count t₄ 4 3 (by omega) b4 w4 (by decide),
      H.count t₅ 6 4 (by omega) b5 w5 (by decide), H.count t₆ 7 5 (by omega) b6 w6 (by decide)⟩
  · have st := H.step t h1 h2
    -- on each interval the position is known at t, and it changes at t only at the end of the interval
    by_cases six : t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆
    · have K : t = t₁ ∨ t = t₄ → S t = 1 ∧ f t = 1 := by
        rintro (g | g) <;> rw [g]
        · exact (H.active t₁ 0 a1 b1 w1 d1).1 (by decide)
        · exact (H.active t₄ 4 (by omega) b4 w4 d4).1 (by decide)
      have G : t = t₂ ∨ t = t₃ ∨ t = t₅ ∨ t = t₆ → S t = 1 ∧ f t = 0 := by
        rintro (g | g | g | g) <;> rw [g]
        · exact (H.active t₂ 2 (by omega) b2 w2 d2).2 (by decide)
        · exact (H.active t₃ 3 (by omega) b3 w3 d3).2 (by decide)
        · exact (H.active t₅ 6 (by omega) b5 w5 d5).2 (by decide)
        · exact (H.active t₆ 7 (by omega) b6 w6 d6).2 (by decide)
      refine ⟨st.1, st.2.1, st.2.2.1, ?_⟩
      by_cases g : t = t₁ ∨ t = t₄
      · obtain ⟨k1, k2⟩ := K g
        exact ⟨Nat.le_of_eq k2, ⟨fun _ => g, fun _ => k2⟩, ⟨fun _ => six, fun _ => k1⟩⟩
      · have g' : t = t₂ ∨ t = t₃ ∨ t = t₅ ∨ t = t₆ := by
          rcases six with k | k | k | k | k | k
          · exact absurd (Or.inl k) g
          · exact Or.inl k
          · exact Or.inr (Or.inl k)
          · exact absurd (Or.inr k) g
          · exact Or.inr (Or.inr (Or.inl k))
          · exact Or.inr (Or.inr (Or.inr k))
        obtain ⟨k1, k2⟩ := G g'
        exact ⟨by rw [k2]; exact Nat.zero_le 1, ⟨fun k => absurd (k2.symm.trans k) (by decide), fun k => absurd k g⟩,
          ⟨fun _ => six, fun _ => k1⟩⟩
    · have rest : w (t+1) = w t := by
        rcases (show t < t₁ ∨ (t₁+1 ≤ t ∧ t < t₂) ∨ (t₂+1 ≤ t ∧ t < t₃) ∨ (t₃+1 ≤ t ∧ t < t₄) ∨ (t₄+1 ≤ t ∧ t < t₅) ∨
            (t₅+1 ≤ t ∧ t < t₆) ∨ t₆+1 ≤ t by omega) with k | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ | k
        · exact (c1 (t+1) (by omega) k).trans (c1 t h1 (by omega)).symm
        · exact (c2 (t+1) (by omega) l).trans (c2 t k (by omega)).symm
        · exact (c3 (t+1) (by omega) l).trans (c3 t k (by omega)).symm
        · exact (c4 (t+1) (by omega) l).trans (c4 t k (by omega)).symm
        · exact (c5 (t+1) (by omega) l).trans (c5 t k (by omega)).symm
        · exact (c6 (t+1) (by omega) l).trans (c6 t k (by omega)).symm
        · exact (c7 (t+1) (by omega) h2).trans (c7 t k (by omega)).symm
      have zero := H.idle t h1 h2 rest
      exact ⟨st.1, st.2.1, st.2.2.1, by rw [zero.2]; exact Nat.zero_le 1,
        ⟨fun k => absurd (zero.2.symm.trans k) (by decide), fun k => absurd (k.elim Or.inl fun g => Or.inr (Or.inr (Or.inr (Or.inl g)))) six⟩,
        ⟨fun k => absurd (zero.1.symm.trans k) (by decide), fun k => absurd k six⟩⟩

end After

/-! ## The free sides

The declarations of this section and of the next one, up to `pos_closed`, are copies of the private declarations of these names in
YThreeVisit.lean, where their earlier sources are credited. Their column i is the I of the header. -/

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

/-! ## The profile (3, 0) after q -/

/-- **The free sides after q.** In the profile (3, 0) and strictly after q, (z, 1) does not use its side away from (I, 1), and (I, 1)
uses its side `linkSide I z` only together with south. The proof is the control of the free sides in `y_three_forced_visit`, applied off e
and q. -/
theorem y_three_post_q_free (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    ∀ t, q < t → t < v →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide I z).opposite⟩ ∧
      (OnGamma (lapIter t Parity.blank) ⟨(I,1),linkSide I z⟩ →
        OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩) := by
  intro t h1 h2
  have late := (y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB).1
  obtain ⟨-, -, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, -, ⟨q1, -⟩, -, doubles⟩ := ha
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  have hout' : edgeWeight u v ⟨(I-z,0),linkSide I z⟩ = 0 := by
    rw [dir, side]
    exact hout
  have h0 : u ≤ t := by omega
  refine free_sides_of_loop u v hu hv huv h I z hsel hfar t h0 h2 (unused_of_zero u v _ hB t h0 h2) fun hc => ?_
  rcases crossing_loop_or_double u v I z hsel hout' t h0 h2 hc with g | g
  · exact g
  · have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
    rw [dir] at hc'
    have := (doubles t h0 h2).2.2.2.2.mp ⟨g.2, hc'⟩
    omega

/-- The two upper cells satisfy `After` on [q+1, v). Also U.south has an even count at q+1. If H is at the start of G after the lap q,
which `After.start` shows, then it is single at q exactly if its position there is odd. -/
private theorem after_q (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    After (q+1) v (pos (z,1) (linkSide I z)) (fun t => ind t 0 ⟨(z,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(z,1),(linkSide I z).opposite⟩) (fun t => ind t 0 ⟨(z,1),Side.south⟩)
      (fun t => ind t 0 ⟨(z,1),Side.north⟩) (pos (I,1) (linkSide I z).opposite) (fun t => ind t 0 ⟨(I,1),linkSide I z⟩)
      (fun t => ind t 0 ⟨(I,1),Side.south⟩) (fun t => ind t 0 ⟨(I,1),Side.north⟩)
      (fun t => countAt t ⟨(z,1),linkSide I z⟩) (fun t => countAt t ⟨(I,1),Side.south⟩) ∧
    (∀ t, ind t 0 ⟨(I,1),(linkSide I z).opposite⟩ = ind t 0 ⟨(z,1),linkSide I z⟩) ∧
    countAt (q+1) ⟨(I,1),Side.south⟩ % 2 = 0 ∧
    (pos (z,1) (linkSide I z) (q+1) % 4 = 2 →
      (visitCount (lapIter q Parity.blank) (z,1) = 1 ↔ pos (z,1) (linkSide I z) q % 2 = 1)) := by
  have free := y_three_post_q_free u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨weight, quiet, southH, -, -, southU⟩ :=
    y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨eq, before, mE, -, -, -, -, mH, mU, dU⟩ :=
    y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨e1, -⟩, ⟨q1, q2, pq, -⟩, -⟩ := ha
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
  have shared := upper_link hadj
  have use := fun t p => ind_one_iff t 0 p
  have lapH := fun t => cell_lap t (z,1) (linkSide I z) hm
  have lapU := fun t => cell_lap t (I,1) (linkSide I z).opposite hm'
  rw [opp] at lapU
  -- the blocks at u are those at the first visits
  have still : ∀ (x : Cell) (l : Side) (n : Nat), u ≤ n → (∀ t, u ≤ t → t < n → visitCount (lapIter t Parity.blank) x = 0) →
      pos x l n = pos x l u := fun x l n hn hx => along (fun t => pos x l t = pos x l u) u n rfl (fun t k1 k2 ih => by
    have next : blankVisitTotal (t+1) x = blankVisitTotal t x + visitCount (lapIter t Parity.blank) x :=
      PlateauSixLap.blankVisitTotal_succ t x
    rw [hx t k1 k2] at next
    show pos x l (t+1) = pos x l u
    rw [← ih]
    unfold pos
    rw [next]
    rfl) n hn (Nat.le_refl n)
  have stH := still (z,1) (linkSide I z) q q1 fun t k1 k2 => (before t k1 k2).2.2.1
  have stU := still (I,1) (linkSide I z).opposite e e1 fun t k1 k2 =>
    ((before t k1 (by omega)).2.2.2).trans (ite_eq_right (by omega))
  have blockH : pos (z,1) (linkSide I z) q % 4 < 2 := by
    rcases south_partner q (z,1) _ hm with k | k
    · exact k.1
    · exact absurd (mH.symm.trans k.2) (side_ne _)
  have blockE : pos (I,1) (linkSide I z).opposite e % 4 < 2 := by
    rcases south_partner e (I,1) _ hm' with k | k
    · exact k.1
    · exact absurd (mE.symm.trans k.2) (side_ne _)
  have blockU : 2 ≤ pos (I,1) (linkSide I z).opposite q % 4 := by
    rcases south_partner q (I,1) _ hm' with k | k
    · exact absurd (k.2.symm.trans mU) (side_ne _).symm
    · exact k.1
  have endH := pos_closed u v _ (linkSide I z) (h.2.1 (z,1))
  have endU := pos_closed u v _ (linkSide I z).opposite (h.2.1 (I,1))
  have lH := lapH q
  have lU := lapU q
  have sH := (use q ⟨(z,1),Side.south⟩).mpr ((southH q q1 q2).mpr rfl)
  have sU := (use q ⟨(I,1),Side.south⟩).mpr southU
  have vH : _ = visitCount (lapIter q Parity.blank) (z,1) := ind_opp q 0 (z,1) (linkSide I z)
  have vU : _ = visitCount (lapIter q Parity.blank) (I,1) := ind_opp q 0 (I,1) (linkSide I z)
  unfold Lap at lH lU
  have c0 := along (fun t => countAt t ⟨(I,1),Side.south⟩ = countAt u ⟨(I,1),Side.south⟩) u q rfl (fun t k1 k2 ih => by
    have := countAt_step t ⟨(I,1),Side.south⟩
    have : ind t 0 ⟨(I,1),Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr fun g =>
      (visitCount_zero_iff _ _).mp (quiet t k1 k2).1 _ ((upper_south t I).mp g)
    show countAt (t+1) _ = _
    omega) q q1 (Nat.le_refl q)
  have c1 := countAt_step q ⟨(I,1),Side.south⟩
  have c2 := countAt_mod_two_on_gamma q _ southU
  have c3 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(I,1),Side.south⟩
  rw [weight_congr u v (Nat.le_of_lt huv) _ _ fun t => upper_south t I, weight] at c3
  refine ⟨{
    av := q2
    lapH := fun t _ _ => lapH t
    lapU := fun t _ _ => shared t ▸ lapU t
    stepF := fun t => countAt_step t _
    stepC := fun t => countAt_step t _
    south := fun t k1 k2 => (ind_zero_iff t 0 _).mpr fun g => by
      have := (southH t (by omega) k2).mp g
      omega
    freeH := fun t k1 k2 => (ind_zero_iff t 0 _).mpr (free t k1 k2).1
    freeU := fun t k1 k2 g => (use t _).mpr ((free t k1 k2).2 ((use t _).mp g))
    six := ?_
    startH := ?_
    startU := ?_
    endH := ?_
    endU := ?_ }, shared, ?_, fun g => ?_⟩
  · show countAt v _ = countAt (q+1) _ + 6
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- **The units after q.** In the profile (3, 0) the cell H = (z, 1) is visited once at q exactly if its symbol there is odd. After the lap q
both H and U = (I, 1) have an even symbol and pair south with the side opposite to `linkSide I z`, which is the free side of H and the
shared side of U. On [q+1, v) H has two units and U has eight, with six uses of south and of `linkSide I z` and two of the other sides. -/
theorem y_three_post_q_units (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    (visitCount (lapIter q Parity.blank) (z,1) = 1 ↔
      (lapIter q Parity.blank (z,1)).val % 2 = 1) ∧
    (tiling (lapIter (q+1) Parity.blank) (z,1)).mate Side.south = (linkSide I z).opposite ∧
    (lapIter (q+1) Parity.blank (z,1)).val % 2 = 0 ∧
    (tiling (lapIter (q+1) Parity.blank) (I,1)).mate Side.south = (linkSide I z).opposite ∧
    (lapIter (q+1) Parity.blank (I,1)).val % 2 = 0 ∧
    visitTotal (q+1) v (z,1) = 2 ∧ visitTotal (q+1) v (I,1) = 8 ∧
    edgeWeight (q+1) v ⟨(I,1),Side.south⟩ = 6 ∧
    edgeWeight (q+1) v ⟨(I,1),linkSide I z⟩ = 6 ∧
    edgeWeight (q+1) v ⟨(I,1),(linkSide I z).opposite⟩ = 2 ∧
    edgeWeight (q+1) v ⟨(I,1),Side.north⟩ = 2 := by
  obtain ⟨H, shared, -, single⟩ := after_q u v hu hv huv h heq hs b m e q ha I z hy hA hB
  have av := H.av
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have sH := H.start
  have sU := H.startU
  have tH := H.two.2
  have tU := H.eight
  have p0 := pos_parity (z,1) (linkSide I z) q
  have p1 := pos_parity (z,1) (linkSide I z) (q+1)
  have p2 := pos_parity (I,1) (linkSide I z).opposite (q+1)
  have totH : visitTotal (q+1) v (z,1) = 2 := by
    unfold pos at tH
    unfold visitTotal
    omega
  have totU : visitTotal (q+1) v (I,1) = 8 := by
    unfold pos at tU
    unfold visitTotal
    omega
  have wS : edgeWeight (q+1) v ⟨(I,1),Side.south⟩ = 6 := by
    have k : countAt v ⟨(I,1),Side.south⟩ = countAt (q+1) ⟨(I,1),Side.south⟩ + 6 := H.six
    unfold edgeWeight
    omega
  have wF : edgeWeight (q+1) v ⟨(I,1),(linkSide I z).opposite⟩ = 2 := by
    have k : countAt v ⟨(z,1),linkSide I z⟩ = countAt (q+1) ⟨(z,1),linkSide I z⟩ + 2 := H.two.1
    rw [weight_congr (q+1) v av _ ⟨(z,1),linkSide I z⟩ fun t =>
      ((ind_one_iff t 0 _).symm.trans (by rw [shared t])).trans (ind_one_iff t 0 _)]
    unfold edgeWeight
    omega
  have horizontal := visitTotal_eq_east_add_west av (I,1)
  have wN : edgeWeight (q+1) v ⟨(I,1),Side.north⟩ = 2 := by
    have k1 := blankVisitTotal_eq_north_add_south (q+1) (I,1)
    have k2 := blankVisitTotal_eq_north_add_south v (I,1)
    rw [← countAt_eq, ← countAt_eq] at k1 k2
    have k3 := countAt_add_edgeWeight av ⟨(I,1),Side.south⟩
    have k4 := countAt_add_edgeWeight av ⟨(I,1),Side.north⟩
    have k5 := blankVisitTotal_add_visitTotal av (I,1)
    omega
  refine ⟨(single sH).trans ?_, ?_, ?_, ?_, ?_, totH, totU, wS, ?_, wF, wN⟩
  · rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega
  · rcases south_partner (q+1) (z,1) _ hm with k | k
    · omega
    · exact k.2
  · rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega
  · rcases south_partner (q+1) (I,1) _ hm' with k | k
    · exact k.2
    · omega
  · rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega
  · rcases hm with g | g <;> rw [g] at wF ⊢
    · have k : edgeWeight (q+1) v ⟨(I,1),Side.west⟩ = 2 := wF
      omega
    · have k : edgeWeight (q+1) v ⟨(I,1),Side.east⟩ = 2 := wF
      omega

/-- The visit counts of H and U on one lap from the uses of f and of the free side of U. -/
private theorem lap_counts {t t₁ t₂ t₃ t₄ t₅ t₆ f R : Nat} (hf : f ≤ 1) (hR : R ≤ 1) (h1 : f = 1 ↔ t = t₁ ∨ t = t₄)
    (h2 : R = 1 ↔ t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆) :
    f = (if t = t₁ ∨ t = t₄ then 1 else 0) ∧
    f + R = (if t = t₁ ∨ t = t₄ then 2 else if t = t₂ ∨ t = t₃ ∨ t = t₅ ∨ t = t₆ then 1 else 0) := by
  by_cases g : t = t₁ ∨ t = t₄
  · have f1 := h1.mpr g
    have R1 := h2.mpr (g.elim Or.inl fun k => Or.inr (Or.inr (Or.inr (Or.inl k))))
    rw [ite_eq_left g, ite_eq_left g, f1, R1]
    exact ⟨rfl, rfl⟩
  · have f0 : f = 0 := by
      have : f ≠ 1 := fun k => g (h1.mp k)
      clear h1 h2 g
      omega
    rw [ite_eq_right g, ite_eq_right g, f0, Nat.zero_add]
    refine ⟨rfl, ?_⟩
    by_cases g' : t = t₂ ∨ t = t₃ ∨ t = t₅ ∨ t = t₆
    · rw [ite_eq_left g']
      refine h2.mpr ?_
      rcases g' with k | k | k | k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))
    · rw [ite_eq_right g']
      have : R ≠ 1 := fun k => by
        rcases h2.mp k with k | k | k | k | k | k
        · exact g (Or.inl k)
        · exact g' (Or.inl k)
        · exact g' (Or.inr (Or.inl k))
        · exact g (Or.inr k)
        · exact g' (Or.inr (Or.inr (Or.inl k)))
        · exact g' (Or.inr (Or.inr (Or.inr k)))
      clear h1 h2 g g'
      omega

/-- The north uses n of H from its south uses s and visit counts c. The count at q is x. -/
private theorem north_h {t q t₁ t₄ n s c x : Nat} (h1 : q < t₁) (h4 : q < t₄) (ns : n + s = c) (before : t < q → c = 0)
    (at_q : t = q → s = 1 ∧ c = x) (after : q < t → (n = 1 ↔ t = t₁ ∨ t = t₄)) :
    n = 1 ↔ t = t₁ ∨ t = t₄ ∨ (t = q ∧ x = 2) := by
  rcases Nat.lt_trichotomy t q with g | g | g
  · have := before g
    clear at_q after
    omega
  · have := at_q g
    clear before after
    omega
  · have := after g
    clear before at_q after
    omega

/-- The north uses n of U from its south uses s and visit counts c. -/
private theorem north_u {t e q t₁ t₄ n s c : Nat} (he : e < q) (h1 : q < t₁) (h4 : q < t₄) (ns : n + s = c)
    (at_e : t = e → n = 1) (before : t < q → t ≠ e → c = 0) (at_q : t = q → s = 1 ∧ c = 2)
    (after : q < t → (n = 1 ↔ t = t₁ ∨ t = t₄)) : n = 1 ↔ t = e ∨ t = q ∨ t = t₁ ∨ t = t₄ := by
  by_cases k : t = e
  · exact ⟨fun _ => Or.inl k, fun _ => at_e k⟩
  rcases Nat.lt_trichotomy t q with g | g | g
  · have := before g k
    clear at_e before at_q after
    omega
  · have := at_q g
    clear at_e before at_q after
    omega
  · have := after g
    clear at_e before at_q after
    omega

/-- **The schedule after q.** In the profile (3, 0) there are laps t₁ < ... < t₆ with `YPostQSchedule`. The parities alternate because
these laps carry the successive uses of (I, 1).south after the one at q. The row-two clause comes from the north uses of (z, 1) and
(I, 1), before q from `y_three_forced_visit`, at q from the visit counts there, and after q from the shared edge. -/
theorem y_three_post_q_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    ∃ t₁ t₂ t₃ t₄ t₅ t₆ : Nat, YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆ := by
  obtain ⟨H, shared, even, -⟩ := after_q u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, -, southH, -, -, southU⟩ := y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨eq, before, -, -, northE, -, -, -, -, dU⟩ :=
    y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, -, ⟨q1, q2, -⟩, -⟩ := ha
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, o1, o2, o3, o4, o5, o6, o7, ⟨n1, n2, n3, n4, n5, n6⟩, laps⟩ := H.ranks
  have use := fun t p => ind_one_iff t 0 p
  have o8 : q < t₄ := by omega
  have parity : ∀ t k, q+1 ≤ t → t < v → (t = t₁ ∨ t = t₂ ∨ t = t₃ ∨ t = t₄ ∨ t = t₅ ∨ t = t₆) →
      countAt t ⟨(I,1),Side.south⟩ = countAt (q+1) ⟨(I,1),Side.south⟩ + k → t % 2 = k % 2 := fun t k k1 k2 g n => by
    have r := countAt_mod_two_on_gamma t _ ((use t _).mp ((laps t k1 k2).2.2.2.2.2.mpr g))
    clear laps g
    omega
  have r1 := parity t₁ 0 (by omega) (by omega) (Or.inl rfl) n1
  have r2 := parity t₂ 1 (by omega) (by omega) (Or.inr (Or.inl rfl)) n2
  have r3 := parity t₃ 2 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))) n3
  have r4 := parity t₄ 3 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) n4
  have r5 := parity t₅ 4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) n5
  have r6 := parity t₆ 5 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) n6
  -- after q the visits to H are its uses of the shared edge
  have visH : ∀ t, q < t → t < v → visitCount (lapIter t Parity.blank) (z,1) = ind t 0 ⟨(z,1),linkSide I z⟩ := fun t h1 h2 => by
    have o : _ = visitCount (lapIter t Parity.blank) (z,1) := ind_opp t 0 (z,1) (linkSide I z)
    have k : ind t 0 ⟨(z,1),(linkSide I z).opposite⟩ = 0 := H.freeH t h1 h2
    exact (o.symm.trans (congrArg _ k))
  refine ⟨t₁, t₂, t₃, t₄, t₅, t₆, o1, o2, o3, o4, o5, o6, o7, r1, r2, r3, r4, r5, r6, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · obtain ⟨l1, l2, -, l4, l5, l6⟩ := laps t h1 h2
    have l7 : ind t 0 ⟨(I,1),linkSide I z⟩ = 1 ↔ _ := (iff_of_eq (congrArg (· = 1) l2)).trans l6
    have vU : _ = visitCount (lapIter t Parity.blank) (I,1) := ind_opp t 0 (I,1) (linkSide I z)
    rw [shared t, Nat.add_comm] at vU
    obtain ⟨c1, c2⟩ := lap_counts l4 (ind_le_one _ _ _) l5 l7
    exact ⟨(visH t h1 h2).trans c1, vU.symm.trans c2, (use t _).symm.trans l5, (use t _).symm.trans l6,
      (use t _).symm.trans l7⟩
  · have xH : ind t 0 ⟨(z,2),Side.south⟩ = ind t 0 ⟨(z,1),Side.north⟩ := ind_cross t 0 ⟨(z,1),Side.north⟩
    have xU : ind t 0 ⟨(I,2),Side.south⟩ = ind t 0 ⟨(I,1),Side.north⟩ := ind_cross t 0 ⟨(I,1),Side.north⟩
    have vH : _ = visitCount (lapIter t Parity.blank) (z,1) := ind_ns t 0 (z,1)
    have vU : _ = visitCount (lapIter t Parity.blank) (I,1) := ind_ns t 0 (I,1)
    have southq : ∀ x : Int, OnGamma (lapIter q Parity.blank) ⟨(x,1),Side.south⟩ → t = q →
        ind t 0 ⟨(x,1),Side.south⟩ = 1 := fun x g k => (use t _).mpr (k ▸ g)
    refine ⟨(use t _).symm.trans ((iff_of_eq (congrArg (· = 1) xH)).trans (north_h o1 o8 vH (fun g => (before t h1 g).2.2.1)
        (fun g => ⟨southq z ((southH q q1 q2).mpr rfl) g, by rw [g]⟩) fun g => ?_)),
      (use t _).symm.trans ((iff_of_eq (congrArg (· = 1) xU)).trans (north_u eq o1 o8 vU (fun g => (use t _).mpr (g ▸ northE))
        (fun g k => ((before t h1 g).2.2.2).trans (ite_eq_right k)) (fun g => ⟨southq I southU g, by rw [g]; exact dU⟩) fun g => ?_))⟩
    · have sH : ind t 0 ⟨(z,1),Side.south⟩ = 0 := H.south t g h2
      have k : ind t 0 ⟨(z,1),Side.north⟩ = ind t 0 ⟨(z,1),linkSide I z⟩ :=
        ((congrArg (ind t 0 ⟨(z,1),Side.north⟩ + ·) sH).symm.trans vH).trans (visH t g h2)
      rw [k]
      exact (laps t g h2).2.2.2.2.1
    · have k : ind t 0 ⟨(I,1),Side.north⟩ = ind t 0 ⟨(z,1),linkSide I z⟩ := (laps t g h2).2.2.1
      rw [k]
      exact (laps t g h2).2.2.2.2.1

end TurmiteLean.Highways.PlateauBoundary
