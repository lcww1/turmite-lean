import TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero

/-!
# The order of the visits in the profile (4, 1)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1, in the notation of
OneLevelYInterface.lean. The laps m, e, q are as in `OneLevelDoubles`, and (I, z) is a selected interface in the direction of
Y = `pairCell (otherBlock b)`. Put P = (I, 0) and Z = (z, 0). The side of Z towards P is assumed to have weight 4 and the opposite
side weight 1. Laps are absolute and lie in [u, v).

**Results.**
* `y_four_one_visit_order`: Z is visited on exactly five laps, once on each, in the order r < r + 1 < e < q < w with r and w even.
  The laps r and r + 1 use south and the link, e and q the link and north, and w north and the side away from P.
* `y_four_one_lower_interval`: e < q, the north side of P has weight at least 4 over [u, e), and neither P nor Z is visited
  strictly between e and q.

**Route.** The visit total of Z grows by five and its rotor agrees at the two ends, so the total at u is even. Before e and q the
south counter is even, so the total has the parity of the lap, and both laps meet the block pairing the link with north. The south
weight is 2 and only e and q use the link without south, so every south use also uses the link. The away side is not used on an
odd lap. If the first unit were in the block of e and q, the last one would be too, and no lap could make it. So e and q make the
third and the fourth unit. The even south counter at e forces the first two units to use south, on an even lap and the next one.
At P the counts over [r, q] and [e, q] give north weights 6 and 2.

**Scope.** The order of e and q is a conclusion, and no schedule is used. The results are necessary conditions. It is not shown that
the profile (4, 1) occurs, nor that it does not. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Counters with bounded steps -/

/-- A sequence that does not decrease at any step of [x, y) does not decrease from x to y. -/
private theorem steps_mono (F : Nat → Nat) (x : Nat) : ∀ y, x ≤ y → (∀ t, x ≤ t → t < y → F t ≤ F (t+1)) → F x ≤ F y
  | 0, h, _ => by
    obtain rfl : x = 0 := by omega
    exact Nat.le_refl _
  | y+1, h, hF => by
    rcases Nat.lt_or_eq_of_le h with g | g
    · exact Nat.le_trans (steps_mono F x y (by omega) fun t a b => hF t a (by omega)) (hF y (by omega) (by omega))
    · rw [g]
      exact Nat.le_refl _

/-- A sequence passes every level between its values at u and v. -/
private theorem passes (F : Nat → Nat) (u k : Nat) (hu : F u ≤ k) : ∀ v, u ≤ v → k < F v →
    ∃ t, u ≤ t ∧ t < v ∧ F t ≤ k ∧ k < F (t+1)
  | 0, h, hk => by
    obtain rfl : u = 0 := by omega
    omega
  | v+1, h, hk => by
    by_cases g : k < F v
    · by_cases e : u = v + 1
      · rw [← e] at hk
        omega
      · obtain ⟨t, a, b, c⟩ := passes F u k hu v (by omega) g
        exact ⟨t, a, by omega, c⟩
    · by_cases e : u = v + 1
      · rw [← e] at hk
        omega
      · exact ⟨v, by omega, by omega, by omega, hk⟩

/-- One if e < x, and zero otherwise. -/
private def past (e x : Nat) : Nat := (x-e) - (x-e-1)

private theorem past_step (e x : Nat) :
    (x = e → past e (x+1) = past e x + 1) ∧ (x ≠ e → past e (x+1) = past e x) := by
  unfold past
  omega

private theorem past_ends (e u v : Nat) (h : u ≤ e) (hv : e < v) : past e u = 0 ∧ past e v = 1 := by
  unfold past
  omega

/-! ## The order of the five units -/

/-- The counters A, B, S, N of the link, away, south and north sides of Z before each lap, and the uses a, b, s, n on it. The block
pairing the link with south is the half κ of the symbol cycle. -/
private structure Units (u v e q κ : Nat) (A B S N a b s n : Nat → Nat) : Prop where
  stepA : ∀ t, A (t+1) = A t + a t
  stepB : ∀ t, B (t+1) = B t + b t
  stepS : ∀ t, S (t+1) = S t + s t
  stepN : ∀ t, N (t+1) = N t + n t
  total : ∀ t, A t + B t = N t + S t
  le : ∀ t, a t ≤ 1 ∧ b t ≤ 1 ∧ s t ≤ 1 ∧ n t ≤ 1
  half : κ < 2
  inC : ∀ t, (A t + B t) / 2 % 2 = κ → a t = s t ∧ b t = n t
  outC : ∀ t, (A t + B t) / 2 % 2 ≠ κ → a t = n t ∧ b t = s t
  parS : ∀ t, s t = 1 → S t % 2 = t % 2
  parN : ∀ t, n t = 1 → N t % 2 = t % 2
  axis : ∀ t, s t = 0 → S t % 2 = 0
  pair : ∀ t, t % 2 = 0 → s t = 1 → s (t+1) = 1
  link : ∀ t, u ≤ t → t < v → (a t = 1 ∧ s t = 0 ↔ t = e ∨ t = q)
  away : ∀ t, u ≤ t → t < v → b t = 1 → t % 2 = 0
  he : u ≤ e ∧ e < v ∧ e % 2 = 0
  hq : u ≤ q ∧ q < v ∧ q % 2 = 1
  endA : A v = A u + 4
  endB : B v = B u + 1
  endS : S v = S u + 2
  rotor : (A v + B v) / 2 % 2 = (A u + B u) / 2 % 2

/-- With k even, the values among k, ..., k + 4 in the other half of the cycle are k + 2 and k + 3. -/
private theorem middle_offsets (k x : Nat) (hk : k % 2 = 0) (h1 : k ≤ x) (h2 : x ≤ k+4) (h : x / 2 % 2 ≠ k / 2 % 2) :
    x = k+2 ∨ x = k+3 := by
  omega

section Order
variable {u v e q κ : Nat} {A B S N a b s n : Nat → Nat} (H : Units u v e q κ A B S N a b s n)
include H

private theorem Units.mono (x y : Nat) (h : x ≤ y) : A x ≤ A y ∧ B x ≤ B y ∧ S x ≤ S y ∧ N x ≤ N y :=
  ⟨steps_mono A x y h fun t _ _ => by have := H.stepA t; omega, steps_mono B x y h fun t _ _ => by have := H.stepB t; omega,
   steps_mono S x y h fun t _ _ => by have := H.stepS t; omega, steps_mono N x y h fun t _ _ => by have := H.stepN t; omega⟩

/-- Every south use is also a link use. The laps e and q account for the difference of the weights 4 and 2. -/
private theorem Units.south_link (t : Nat) (ht : u ≤ t) (htv : t < v) (hs : s t = 1) : a t = 1 := by
  have he := H.he
  have hq := H.hq
  have eA := H.endA
  have eS := H.endS
  have pe := past_ends e u v he.1 he.2.1
  have pq := past_ends q u v hq.1 hq.2.1
  have step : ∀ x, u ≤ x → x < v →
      S x + past e x + past q x + (A v - A x) + a x ≤ S (x+1) + past e (x+1) + past q (x+1) + (A v - A (x+1)) + a x := by
    intro x h1 h2
    have m := (H.mono (x+1) v h2).1
    have sA := H.stepA x
    have sS := H.stepS x
    have l := H.le x
    have k := H.link x h1 h2
    have p1 := past_step e x
    have p2 := past_step q x
    have r : A v - A x = A v - A (x+1) + a x := by omega
    rw [r]
    by_cases g : x = e
    · have := k.mpr (Or.inl g)
      have := p1.1 g
      have := p2.2 (by omega)
      omega
    · by_cases g' : x = q
      · have := k.mpr (Or.inr g')
        have := p1.2 g
        have := p2.1 g'
        omega
      · have : ¬ (a x = 1 ∧ s x = 0) := fun f => (k.mp f).elim g g'
        have := p1.2 g
        have := p2.2 g'
        omega
  have m1 := steps_mono (fun x => S x + past e x + past q x + (A v - A x)) u t ht
    fun x h1 h2 => Nat.le_of_add_le_add_right (step x h1 (by omega))
  have m2 := steps_mono (fun x => S x + past e x + past q x + (A v - A x)) (t+1) v htv
    fun x h1 h2 => Nat.le_of_add_le_add_right (step x (by omega) h2)
  have m := (H.mono (t+1) v htv).1
  have m' := (H.mono u t ht).1
  have sA := H.stepA t
  have sS := H.stepS t
  have l := H.le t
  have k := H.link t ht htv
  have ne : ¬ (t = e ∨ t = q) := fun g => by have := (k.mpr g).2; omega
  have p1 := (past_step e t).2 fun g => ne (Or.inl g)
  have p2 := (past_step q t).2 fun g => ne (Or.inr g)
  omega

/-- At e and q only the link and north are used, in the block pairing them, and the visit total has the parity of the lap. -/
private theorem Units.at_link (t : Nat) (ht : u ≤ t) (htv : t < v) (h : t = e ∨ t = q) :
    a t = 1 ∧ b t = 0 ∧ s t = 0 ∧ n t = 1 ∧ (A t + B t) / 2 % 2 ≠ κ ∧ (A t + B t) % 2 = t % 2 := by
  have k := (H.link t ht htv).mpr h
  have c := H.inC t
  have ne : (A t + B t) / 2 % 2 ≠ κ := fun g => by have := c g; omega
  have o := H.outC t ne
  have p := H.parN t (by omega)
  have x := H.axis t k.2
  have tot := H.total t
  exact ⟨k.1, by omega, k.2, by omega, ne, by omega⟩

/-- A lap whose unit lies in the block of e and q is e, is q, or is a double visit. -/
private theorem Units.other_block (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : (A t + B t) / 2 % 2 ≠ κ) (hv : 0 < a t + b t) :
    t = e ∨ t = q ∨ (a t = 1 ∧ b t = 1 ∧ n t = 1 ∧ s t = 1) := by
  have l := H.le t
  have o := H.outC t hc
  by_cases g : s t = 1
  · have := H.south_link t ht htv g
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
  · rcases (H.link t ht htv).mp ⟨by omega, by omega⟩ with k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)

/-- The away side is used on an even lap with an even south counter. If the lap also uses north, the visit total before it is even. -/
private theorem Units.away_even (t : Nat) (ht : u ≤ t) (htv : t < v) (hb : b t = 1) :
    t % 2 = 0 ∧ S t % 2 = 0 ∧ (n t = 1 → (A t + B t) % 2 = 0) := by
  have p := H.away t ht htv hb
  have hS : S t % 2 = 0 := by
    have l := H.le t
    by_cases g : s t = 1
    · have := H.parS t g
      omega
    · exact H.axis t (by omega)
  refine ⟨p, hS, fun g => ?_⟩
  have := H.parN t g
  have := H.total t
  omega

/-- The unit at u lies in the block pairing the link with south. -/
private theorem Units.first_block : (A u + B u) / 2 % 2 = κ := by
  refine Classical.byContradiction fun hk => ?_
  have he := H.he
  have hq := H.hq
  have eA := H.endA
  have eB := H.endB
  have hr := H.rotor
  have half := H.half
  have huv : u ≤ v := by omega
  have ke := H.at_link e he.1 he.2.1 (Or.inl rfl)
  have kq := H.at_link q hq.1 hq.2.1 (Or.inr rfl)
  have q1 := H.mono u q hq.1
  have q2 := H.mono (q+1) v hq.2.1
  have q3 := H.stepA q
  have q4 := H.stepB q
  have tq : A q + B q = A u + B u + 1 := by omega
  -- the first unit is e
  obtain ⟨x, x1, x2, x3, x4⟩ := passes (fun t => A t + B t) u (A u + B u) (Nat.le_refl _) v huv (by omega)
  have mx := H.mono u x x1
  have sx := H.stepA x
  have sx' := H.stepB x
  have ex : x = e := by
    rcases H.other_block x x1 x2 (by rw [show A x + B x = A u + B u by omega]; exact hk) (by omega) with g | g | g
    · exact g
    · subst g
      omega
    · exfalso
      rcases Nat.lt_or_ge x q with o | o
      · have := H.mono (x+1) q o
        omega
      · have := H.mono q x o
        omega
  subst ex
  -- no lap makes the last unit
  obtain ⟨y, y1, y2, y3, y4⟩ := passes (fun t => A t + B t) u (A u + B u + 4) (by omega) v huv (by omega)
  have my := H.mono (y+1) v y2
  have sy := H.stepA y
  have sy' := H.stepB y
  have ly := H.le y
  by_cases g : A y + B y = A u + B u + 4
  · rcases H.other_block y y1 y2 (by omega) (by omega) with k | k | k
    · subst k
      omega
    · subst k
      omega
    · omega
  · have bal := H.total y
    have bal' := H.total (y+1)
    have := H.stepS y
    have := H.stepN y
    have := (H.away_even y y1 y2 (by omega)).2.2 (by omega)
    omega

/-- Laps are ordered by the visit totals before them. -/
private theorem Units.ord (x y : Nat) (h : A x + B x < A y + B y) : x < y := by
  rcases Nat.lt_or_ge x y with o | o
  · exact o
  · have := H.mono y x o
    omega

/-- Two laps that find the same visit total and visit Z are equal. -/
private theorem Units.inj (x y : Nat) (h : A x + B x = A y + B y) (h1 : 0 < a x + b x) (h2 : 0 < a y + b y) : x = y := by
  have := H.stepA x
  have := H.stepB x
  have := H.stepA y
  have := H.stepB y
  rcases Nat.lt_trichotomy x y with o | o | o
  · have := H.mono (x+1) y o
    omega
  · exact o
  · have := H.mono (y+1) x o
    omega

/-- The laps e and q make the third and the fourth unit. -/
private theorem Units.link_totals : A e + B e = A u + B u + 2 ∧ A q + B q = A u + B u + 3 := by
  have hk := H.first_block
  have he := H.he
  have hq := H.hq
  have eA := H.endA
  have eB := H.endB
  have hr := H.rotor
  have ke := (H.at_link e he.1 he.2.1 (Or.inl rfl))
  have kq := (H.at_link q hq.1 hq.2.1 (Or.inr rfl))
  have e1 := H.mono u e he.1
  have e2 := H.mono (e+1) v he.2.1
  have e3 := H.stepA e
  have q1 := H.mono u q hq.1
  have q2 := H.mono (q+1) v hq.2.1
  have q3 := H.stepA q
  have par : (A u + B u) % 2 = 0 := by
    clear ke kq
    omega
  have e4 := H.mono e v (by omega)
  have q4 := H.mono q v (by omega)
  have oe := middle_offsets (A u + B u) (A e + B e) par (by omega) (by omega) (by rw [hk]; exact ke.2.2.2.2.1)
  have oq := middle_offsets (A u + B u) (A q + B q) par (by omega) (by omega) (by rw [hk]; exact kq.2.2.2.2.1)
  omega

/-- If the visit total is k before x and larger before y, some lap of [x, y) visits Z with total k before it. Here k lies in the block
pairing the link with south, so the uses of the lap are paired accordingly. -/
private theorem Units.unit_at (x y k : Nat) (hxy : x ≤ y) (h1 : A x + B x = k) (h2 : k < A y + B y)
    (hk : k / 2 % 2 = κ) : ∃ t, x ≤ t ∧ t < y ∧ A t + B t = k ∧ a t = s t ∧ b t = n t ∧ 0 < a t + b t := by
  obtain ⟨t, t1, t2, t3, t4⟩ := passes (fun t => A t + B t) x k (Nat.le_of_eq h1) y hxy h2
  have := H.mono x t t1
  have := H.stepA t
  have := H.stepB t
  have tk : A t + B t = k := by omega
  have c := H.inC t (by rw [tk]; exact hk)
  exact ⟨t, t1, t2, tk, c.1, c.2, by omega⟩

/-- The first two units use the link and south, on an even lap r and on r + 1. -/
private theorem Units.first_two : ∃ r, u ≤ r ∧ r % 2 = 0 ∧ r+1 < e ∧ A r + B r = A u + B u ∧ A (r+1) + B (r+1) = A u + B u + 1 ∧
    (a r = 1 ∧ b r = 0 ∧ s r = 1 ∧ n r = 0) ∧ a (r+1) = 1 ∧ b (r+1) = 0 ∧ s (r+1) = 1 ∧ n (r+1) = 0 := by
  have hk := H.first_block
  have he := H.he
  have te := H.link_totals.1
  have ke := H.at_link e he.1 he.2.1 (Or.inl rfl)
  have par : (A u + B u) % 2 = 0 := by omega
  have se := H.axis e ke.2.2.1
  have mev := H.mono e v (by omega)
  have eB := H.endB
  have Te := H.total e
  obtain ⟨x, x1, xe, tx, c1, c2, c3⟩ := H.unit_at u e (A u + B u) he.1 rfl (by omega) hk
  have lx := H.le x
  have sxA := H.stepA x
  have sxB := H.stepB x
  have sxS := H.stepS x
  have mux := H.mono u x x1
  have mxe := H.mono (x+1) e xe
  have Tx := H.total x
  have Tx' := H.total (x+1)
  -- the second unit, if the first is a single visit
  have second : A (x+1) + B (x+1) = A u + B u + 1 → ∃ y, x < y ∧ y < e ∧ A y + B y = A u + B u + 1 ∧
      a y = s y ∧ b y = n y ∧ a y + b y = 1 := fun g => by
    obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := H.unit_at (x+1) e (A u + B u + 1) xe g (by omega) (by omega)
    have := H.mono (y+1) e y2
    have := H.stepA y
    have := H.stepB y
    exact ⟨y, y1, y2, y3, y4, y5, by omega⟩
  -- the first unit does not use the away side
  have bx : b x = 0 := by
    refine Classical.byContradiction fun g => ?_
    have k := (H.away_even x x1 (by omega) (by omega)).2.1
    by_cases d : a x = 1
    · clear second
      omega
    · obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := second (by omega)
      have := H.mono (x+1) y y1
      have := H.mono (y+1) e y2
      have := H.stepA y
      have := H.stepB y
      have := H.stepS y
      have := H.total y
      have := H.total (y+1)
      clear second
      have by0 : b y = 0 := by omega
      have sy : s y = 1 := by omega
      omega
  obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := second (by omega)
  clear second
  have byz : b y = 0 := by
    refine Classical.byContradiction fun g => ?_
    have := (H.away_even y (by omega) (by omega) (by omega)).2.2 (by omega)
    omega
  have ev : x % 2 = 0 := by
    have := H.stepA y
    have := H.stepB y
    have := H.stepS y
    have := H.mono (x+1) y y1
    have := H.mono (y+1) e y2
    have := H.total y
    have := H.total (y+1)
    have := H.parS x (by omega)
    omega
  have cs := H.pair x ev (by omega)
  have ax1 := H.south_link (x+1) (by omega) (by omega) cs
  obtain rfl : x+1 = y := H.inj (x+1) y (by omega) (by omega) (by omega)
  exact ⟨x, x1, ev, y2, tx, y3, ⟨by omega, bx, by omega, by omega⟩, ax1, byz, cs, by omega⟩

/-- The last unit uses north and the away side, on an even lap after q. -/
private theorem Units.last_unit : ∃ w, q < w ∧ w < v ∧ w % 2 = 0 ∧ A w + B w = A u + B u + 4 ∧ B w = B u ∧
    a w = 0 ∧ b w = 1 ∧ s w = 0 ∧ n w = 1 := by
  have hk := H.first_block
  have hq := H.hq
  have eA := H.endA
  have eB := H.endB
  have eS := H.endS
  have tq := H.link_totals.2
  have kq := H.at_link q hq.1 hq.2.1 (Or.inr rfl)
  have q3 := H.stepA q
  have q4 := H.stepB q
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := H.first_two
  have te := H.link_totals.1
  have eq := H.ord e q (by omega)
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := H.unit_at (q+1) v (A u + B u + 4) hq.2.1 (by omega) (by omega) (by omega)
  have mw := H.mono (w+1) v w2
  have swA := H.stepA w
  have swB := H.stepB w
  have swS := H.stepS w
  have aw : a w = 0 := by
    have := H.mono u r r1
    have := H.mono (r+1+1) w (by omega)
    have := H.stepS r
    have := H.stepS (r+1)
    have := H.le w
    omega
  have bw : b w = 1 := by have := H.le w; omega
  have uw := H.mono u w (by omega)
  exact ⟨w, w1, w2, (H.away_even w (by omega) w2 bw).1, w3, by omega, aw, bw, by omega, by omega⟩

/-- **The order of the units.** The counts for the link up to q are included for later use. -/
private theorem Units.order :
    ∃ r w : Nat, u ≤ r ∧ r % 2 = 0 ∧ r+1 < e ∧ e < q ∧ q < w ∧ w < v ∧ w % 2 = 0 ∧
      A (q+1) = A r + 4 ∧ A (q+1) = A e + 2 ∧
      ∀ t : Nat, u ≤ t → t < v →
        ((t = r ∨ t = r+1) ∧ a t = 1 ∧ b t = 0 ∧ s t = 1 ∧ n t = 0) ∨
        ((t = e ∨ t = q) ∧ a t = 1 ∧ b t = 0 ∧ s t = 0 ∧ n t = 1) ∨
        (t = w ∧ a t = 0 ∧ b t = 1 ∧ s t = 0 ∧ n t = 1) ∨
        (¬ (t = r ∨ t = r+1 ∨ t = e ∨ t = q ∨ t = w) ∧ a t = 0 ∧ b t = 0 ∧ s t = 0 ∧ n t = 0) := by
  have he := H.he
  have hq := H.hq
  obtain ⟨te, tq⟩ := H.link_totals
  have ke := H.at_link e he.1 he.2.1 (Or.inl rfl)
  have kq := H.at_link q hq.1 hq.2.1 (Or.inr rfl)
  have eq := H.ord e q (by omega)
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := H.first_two
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := H.last_unit
  have counts : A (q+1) = A r + 4 ∧ A (q+1) = A e + 2 := by
    have := H.mono u r r1
    have := H.mono r e (by omega)
    have := H.mono e q (by omega)
    have := H.mono (q+1) w w1
    have := H.stepA q
    have := H.stepB q
    clear r6 r7 w6 ke
    omega
  refine ⟨r, w, r1, r2, r3, eq, w1, w2, w3, counts.1, counts.2, fun t h1 h2 => ?_⟩
  by_cases hv : 0 < a t + b t
  · have five : A t + B t = A r + B r ∨ A t + B t = A (r+1) + B (r+1) ∨ A t + B t = A e + B e ∨ A t + B t = A q + B q ∨
        A t + B t = A w + B w := by
      have := H.mono u t h1
      have := H.mono (t+1) v h2
      have := H.stepA t
      have := H.stepB t
      have := H.endA
      have := H.endB
      clear counts r6 r7 w6 ke kq
      omega
    rcases five with g | g | g | g | g
    · obtain rfl := H.inj _ _ g hv (by omega)
      exact Or.inl ⟨Or.inl rfl, r6⟩
    · obtain rfl := H.inj _ _ g hv (by omega)
      exact Or.inl ⟨Or.inr rfl, r7⟩
    · obtain rfl := H.inj _ _ g hv (by omega)
      exact Or.inr (Or.inl ⟨Or.inl rfl, ke.1, ke.2.1, ke.2.2.1, ke.2.2.2.1⟩)
    · obtain rfl := H.inj _ _ g hv (by omega)
      exact Or.inr (Or.inl ⟨Or.inr rfl, kq.1, kq.2.1, kq.2.2.1, kq.2.2.2.1⟩)
    · obtain rfl := H.inj _ _ g hv (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, w6⟩))
  · have z : s t = 0 ∧ n t = 0 := by
      by_cases c : (A t + B t) / 2 % 2 = κ
      · have := H.inC t c
        omega
      · have := H.outC t c
        omega
    refine Or.inr (Or.inr (Or.inr ⟨?_, by omega, by omega, z.1, z.2⟩))
    rintro (g | g | g | g | g) <;> subst g <;> omega

end Order

/-! ## The units of Z -/

private theorem use_iff (t : Nat) (p : LatticeHalfEdge) : OnGamma (lapIter t Parity.blank) p ↔ ind t 0 p = 1 :=
  (ind_one_iff t 0 p).symm

/-- The half of the symbol cycle with a given rotor. -/
private def rotorHalf : Rotor → Nat
  | .left => 0
  | .right => 1

private theorem symbol_half : ∀ x : Symbol, (rotorOf x = .left ↔ x.val / 2 % 2 = 0) ∧ (rotorOf x = .right ↔ x.val / 2 % 2 = 1) := by
  decide

/-- The rotor of a cell is given by the half of its visit total modulo four. -/
private theorem rotor_total (t : Nat) (x : Cell) (r : Rotor) :
    rotorOf (lapIter t Parity.blank x) = r ↔ blankVisitTotal t x / 2 % 2 = rotorHalf r := by
  have k := symbol_half (lapIter t Parity.blank x)
  rw [blank_symbol_val_eq_visitTotal_mod_four] at k
  cases r
  · refine k.1.trans ?_
    show _ ↔ _ = 0
    omega
  · refine k.2.trans ?_
    show _ ↔ _ = 1
    omega

private theorem rS_ne_rN : ∀ (c : Bool) (m : Side), (m = Side.east ∨ m = Side.west) → rS c m ≠ rN c m := by
  intro c m hm
  rcases hm with rfl | rfl <;> cases c <;> decide

/-- In the block `rS` a horizontal side is used together with south, and in the other block together with north. -/
private theorem paired_uses (t : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (rotorOf (lapIter t Parity.blank x) = rS (oddColour x) m → ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.south⟩) ∧
    (rotorOf (lapIter t Parity.blank x) ≠ rS (oddColour x) m → ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.north⟩) := by
  have k := onGamma_mate (lapIter t Parity.blank) x m
  have l := ind_le_one t 0 ⟨x,m⟩
  have ne := rS_ne_rN (oddColour x) m hm
  rw [tiling_apply] at k
  rcases tile_fact (oddColour x) (rotorOf (lapIter t Parity.blank x)) m hm with ⟨e, r⟩ | ⟨e, r⟩
  · rw [e, use_iff, use_iff] at k
    have l' := ind_le_one t 0 ⟨x,Side.south⟩
    exact ⟨fun _ => by omega, fun g => absurd r g⟩
  · rw [e, use_iff, use_iff] at k
    have l' := ind_le_one t 0 ⟨x,Side.north⟩
    exact ⟨fun g => absurd (g.symm.trans r) ne, fun _ => by omega⟩

/-- The visit total is the sum of the counters of a horizontal side and the opposite one. Copied from the private declaration of this
name in LinkInterval.lean. -/
private theorem total_opposite (t : Nat) (x : Cell) {l : Side} (hl : l = Side.east ∨ l = Side.west) :
    blankVisitTotal t x = countAt t ⟨x,l⟩ + countAt t ⟨x,l.opposite⟩ := by
  have k := blankVisitTotal_eq_count t x
  rcases hl with rfl | rfl
  · exact k
  · exact k.trans (Nat.add_comm _ _)

/-- Copied from the private declaration of this name in LinkInterval.lean. -/
private theorem opposite_horizontal {l : Side} (hl : l = Side.east ∨ l = Side.west) :
    l.opposite = Side.east ∨ l.opposite = Side.west := by
  rcases hl with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A half-edge of weight one with an even number of odd uses is used on even laps only. -/
private theorem no_odd_use (u v : Nat) (p : LatticeHalfEdge) (hw : edgeWeight u v p = 1) (ho : oddUses u v p % 2 = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (g : OnGamma (lapIter t Parity.blank) p) : t % 2 = 0 := by
  have k := uses_partition u v (by omega) p
  have o := odd_uses_tally u v (by omega) p
  have m1 := countAt_mono ht p
  have m2 := countAt_mono (show t+1 ≤ v from htv) p
  have st := countAt_step t p
  rw [(use_iff t p).mp g] at st
  have c := countAt_mod_two_on_gamma t p g
  unfold edgeWeight at hw
  omega

section Profile
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
  (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
  (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
  (I z : Int) (hy : SelectedOnY u v b I z)
  (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
  (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1)
include hu hv huv h heq hs ha hy hA hB

/-- The counters and uses of the four sides of Z satisfy `Units`. -/
private theorem profile_units :
    Units u v e q (rotorHalf (rS (oddColour (z,0)) (linkSide I z)))
      (fun t => countAt t ⟨(z,0),linkSide I z⟩) (fun t => countAt t ⟨(z,0),(linkSide I z).opposite⟩)
      (fun t => countAt t ⟨(z,0),Side.south⟩) (fun t => countAt t ⟨(z,0),Side.north⟩)
      (fun t => ind t 0 ⟨(z,0),linkSide I z⟩) (fun t => ind t 0 ⟨(z,0),(linkSide I z).opposite⟩)
      (fun t => ind t 0 ⟨(z,0),Side.south⟩) (fun t => ind t 0 ⟨(z,0),Side.north⟩) := by
  obtain ⟨-, -, -, -, -, south, -, -, -, one, -, -, -, -, -, laps⟩ :=
    eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨e1, e2, pe, -⟩, ⟨q1, q2, pq, -⟩, -⟩ := ha
  have hm := linkSide_horizontal I z
  have tot := fun t => total_opposite t (z,0) hm
  have opp := fun t => ind_opp t 0 (z,0) (linkSide I z)
  have ns := fun t => ind_ns t 0 (z,0)
  have pu := fun t => paired_uses t (z,0) (linkSide I z) hm
  have hle := Nat.le_of_lt huv
  have wS : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 := by
    have k : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 * columnLevel u v I := south
    rw [k, one]
  have odd := horizontal_odd_uses_even u v hu hv huv h z _ (opposite_horizontal hm)
  refine
    { stepA := fun t => countAt_step t _
      stepB := fun t => countAt_step t _
      stepS := fun t => countAt_step t _
      stepN := fun t => countAt_step t _
      total := fun t => ?_
      le := fun t => ⟨ind_le_one t 0 _, ind_le_one t 0 _, ind_le_one t 0 _, ind_le_one t 0 _⟩
      half := ?_
      inC := fun t g => ?_
      outC := fun t g => ?_
      parS := fun t g => countAt_mod_two_on_gamma t _ ((use_iff t _).mpr g)
      parN := fun t g => countAt_mod_two_on_gamma t _ ((use_iff t _).mpr g)
      axis := fun t g => axis_bit_off t z ((ind_zero_iff t 0 _).mp g)
      pair := fun t p g => (use_iff (t+1) _).mp ((mirror_pairing t p z).mp ((use_iff t _).mpr g))
      link := fun t h1 h2 => ?_
      away := fun t h1 h2 g => no_odd_use u v _ hB odd t h1 h2 ((use_iff t _).mpr g)
      he := ⟨e1, e2, pe⟩
      hq := ⟨q1, q2, pq⟩
      endA := ?_
      endB := ?_
      endS := ?_
      rotor := ?_ }
  · have k := blankVisitTotal_eq_north_add_south t (z,0)
    rw [← countAt_eq, ← countAt_eq] at k
    exact (tot t).symm.trans k
  · cases rS (oddColour (z,0)) (linkSide I z) <;> decide
  · rw [← tot t] at g
    have k := (pu t).1 ((rotor_total t (z,0) _).mpr g)
    have := opp t
    have := ns t
    omega
  · rw [← tot t] at g
    have k := (pu t).2 fun f => g ((rotor_total t (z,0) _).mp f)
    have := opp t
    have := ns t
    omega
  · refine Iff.trans ?_ ((laps t h1 h2).trans ⟨fun g => g.elim Or.inr fun k => Or.inl k.1,
      fun g => g.elim (fun k => Or.inr ⟨k, hA⟩) Or.inl⟩)
    exact and_congr (ind_one_iff t 0 _) (ind_zero_iff t 0 _)
  · have := countAt_add_edgeWeight hle ⟨(z,0),linkSide I z⟩
    omega
  · have := countAt_add_edgeWeight hle ⟨(z,0),(linkSide I z).opposite⟩
    omega
  · have := countAt_add_edgeWeight hle ⟨(z,0),Side.south⟩
    omega
  · rw [← tot v, ← tot u, (rotor_total v (z,0) _).mp rfl, (rotor_total u (z,0) _).mp rfl, h.2.1 (z,0)]

end Profile

/-! ## The two results -/

/-- **The order of the visits.** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z) be a selected
interface with (I - z, 0) = Y. If the sides of (z, 0) towards and away from I have weights 4 and 1, the cell (z, 0) is visited once
on each of five laps r < r + 1 < e < q < w of [u, v), with r and w even, and on no other. The clauses give the use of its south,
link, away and north sides on every lap of [u, v). -/
theorem y_four_one_visit_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) :
    ∃ r w : Nat, u ≤ r ∧ r % 2 = 0 ∧ r+1 < e ∧ e < q ∧ q < w ∧ w < v ∧ w % 2 = 0 ∧
      ∀ t : Nat, u ≤ t → t < v →
        visitCount (lapIter t Parity.blank) (z,0) =
          (if t = r ∨ t = r+1 ∨ t = e ∨ t = q ∨ t = w then 1 else 0) ∧
        (OnGamma (lapIter t Parity.blank) (axisHalfEdge z) ↔ t = r ∨ t = r+1) ∧
        (OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide I z⟩ ↔ t = r ∨ t = r+1 ∨ t = e ∨ t = q) ∧
        (OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide I z).opposite⟩ ↔ t = w) ∧
        (OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.north⟩ ↔ t = e ∨ t = q ∨ t = w) := by
  obtain ⟨r, w, r1, r2, r3, o1, o2, w1, w2, -, -, all⟩ :=
    (profile_units u v hu hv huv h heq hs b m e q ha I z hy hA hB).order
  refine ⟨r, w, r1, r2, r3, o1, o2, w1, w2, fun t h1 h2 => ?_⟩
  have k := all t h1 h2
  have vc : _ = visitCount (lapIter t Parity.blank) (z,0) := ind_ns t 0 (z,0)
  rw [use_iff t (axisHalfEdge z), use_iff t ⟨(z,0),linkSide I z⟩, use_iff t ⟨(z,0),(linkSide I z).opposite⟩,
    use_iff t ⟨(z,0),Side.north⟩, ← vc]
  show _ ∧ (ind t 0 ⟨(z,0),Side.south⟩ = 1 ↔ _) ∧ _
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  by_cases g : t = r ∨ t = r+1 ∨ t = e ∨ t = q ∨ t = w
  · rw [ite_eq_left g]
    omega
  · rw [ite_eq_right g]
    omega

/-- The link, seen from (I, 0), is the side opposite to `linkSide I z`. Adapted from the private declaration of this name in
LinkInterval.lean. -/
private theorem link_cross (I z : Int) (hz : z = I-1 ∨ z = I+1) :
    cross ⟨(z,0),linkSide I z⟩ = ⟨(I,0),(linkSide I z).opposite⟩ := by
  rcases link_cases I z hz with ⟨-, r, c⟩ | ⟨-, r, c⟩
  · rw [c, r]; rfl
  · rw [c, r]; rfl

/-- The two half-edges of an edge have the same counter. Copied from the private declaration of this name in LinkInterval.lean. -/
private theorem countAt_cross (t : Nat) (p : LatticeHalfEdge) : countAt t (cross p) = countAt t p := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_crossConsistent t p

/-- **The interval from e to q.** Under the hypotheses of `y_four_one_visit_order`, e < q, the north side of (I, 0) has weight at
least 4 over [u, e), and neither (I, 0) nor (z, 0) is visited on a lap strictly between e and q. -/
theorem y_four_one_lower_interval (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) :
    e < q ∧ 4 ≤ edgeWeight u e ⟨(I,0),Side.north⟩ ∧
      ∀ t : Nat, e < t → t < q →
        visitCount (lapIter t Parity.blank) (I,0) = 0 ∧ visitCount (lapIter t Parity.blank) (z,0) = 0 := by
  obtain ⟨large, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨r, w, r1, r2, r3, o1, o2, w1, w2, c4, c2, all⟩ :=
    (profile_units u v hu hv huv h heq hs b m e q ha I z hy hA hB).order
  obtain ⟨-, ⟨-, -, pe, -⟩, ⟨-, -, pq, -⟩, -⟩ := ha
  have hm := opposite_horizontal (linkSide_horizontal I z)
  have hne := large.1
  have hi := large.2.1
  -- the link laps r, e and q seen from (I, 0)
  have seen : ∀ t, ind t 0 ⟨(z,0),linkSide I z⟩ = 1 → OnGamma (lapIter t Parity.blank) ⟨(I,0),(linkSide I z).opposite⟩ :=
    fun t g => by
      rw [← link_cross I z hz]
      exact (onGamma_cross _ _).mpr ((use_iff t _).mpr g)
  have gr := seen r (by have := all r (by omega) (by omega); omega)
  have ge := seen e (by have := all e (by omega) (by omega); omega)
  have gq := seen q (by have := all q (by omega) (by omega); omega)
  have six := horizontal_interval_count r q (by omega) I hi hne _ hm gr gq
  have two := horizontal_interval_count e q (by omega) I hi hne _ hm ge gq
  rw [← countAt_cross (q+1), ← countAt_cross r, link_cross I z hz] at c4
  rw [← countAt_cross (q+1), ← countAt_cross e, link_cross I z hz] at c2
  -- every use of a horizontal side of (I, 0) comes with north
  have north : ∀ t, OnGamma (lapIter t Parity.blank) ⟨(I,0),(linkSide I z).opposite⟩ → ind t 0 ⟨(I,0),Side.north⟩ = 1 :=
    fun t g => by
      have k0 := even_south_zero t 0 I hi hne
      have k := (side_rotor t 0 (I,0) k0 _ hm ((use_iff t _).mp g)).1
      have := ind_ns t 0 (I,0)
      omega
  have ne := north e ge
  have nq := north q gq
  have se := countAt_step e ⟨(I,0),Side.north⟩
  have sq := countAt_step q ⟨(I,0),Side.north⟩
  have l1 := countAt_mono r1 ⟨(I,0),Side.north⟩
  have l2 := countAt_mono (show r ≤ e by omega) ⟨(I,0),Side.north⟩
  have l3 := countAt_mono (show e+1 ≤ q from o1) ⟨(I,0),Side.north⟩
  unfold edgeWeight at six two ⊢
  refine ⟨o1, by omega, fun t h1 h2 => ⟨?_, ?_⟩⟩
  · have k : _ = visitCount (lapIter t Parity.blank) (I,0) := ind_ns t 0 (I,0)
    have k0 := even_south_zero t 0 I hi hne
    have m1 := countAt_mono (show e+1 ≤ t from h1) ⟨(I,0),Side.north⟩
    have m2 := countAt_mono (show t+1 ≤ q from h2) ⟨(I,0),Side.north⟩
    have st := countAt_step t ⟨(I,0),Side.north⟩
    omega
  · have k : _ = visitCount (lapIter t Parity.blank) (z,0) := ind_ns t 0 (z,0)
    have := all t (by omega) (by omega)
    omega

end TurmiteLean.Highways.PlateauBoundary
