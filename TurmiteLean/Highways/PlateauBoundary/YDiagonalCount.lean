import TurmiteLean.Highways.PlateauBoundary.YRowTwoLink

/-!
# Counts at L, H₂ and the diagonal corner in the profile (3, 0)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. The side d = `linkSide I z` of
(z, 0) has weight 3 and the opposite side -d has weight 0. Laps are absolute and lie in [u, v). Both directions of d are covered.

**Notation.** H = (z, 1), H₂ = (z, 2), L = (2z - I, 1) and C = (2z - I, 2). t₁ and t₄ are as in `YPostQSchedule`.

**Results.**
* `y_single_left_bound`: if H has a single visit at q, L never uses d and has at most one visit. That visit is single, on an even lap,
  and uses -d.
* `y_a_row_two_reduction`: if H₂ is visited at e+2, H is single at q, H₂ starts from an even symbol in the block pairing south with d, has
  no visit before e+2, and uses d on both of t₁, t₄ or on neither.
* `y_a_diagonal_count`: if H₂ is visited at e+2, the side -d of H₂ has weight 3 or 4, and L uses north on an even lap ℓ ≥ e+2.

**Route.** A cell has a position whose residue modulo 4 is 0, 1 in the block K pairing south with d and 2, 3 in the other block G. A side is
used only on laps of the parity of its counter. This gives the first two results. The side -d of H₂ is the side d of C, so C uses d at
e+2, not before, and at least twice. L.north is C.south, so C uses south at most once, on an even lap. After q the K units of C are at
most twice its south uses, and the endpoint blocks then leave three or four uses of d.

**Scope.** All statements are necessary conditions. The visit to H₂ at e+2 is a hypothesis, and it is not shown that the profile (3, 0)
occurs.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

namespace YDiagonal

/-! ## Arithmetic of one cell

`Lap` and `along` are copies of the private declarations of these names in YPostQ.lean. -/

/-- One lap: the position goes from p to p', and f, r, s, n are the uses of d, -d, south and north. -/
def Lap (p p' f r s n : Nat) : Prop :=
  f ≤ 1 ∧ r ≤ 1 ∧ p' = p + f + r ∧ (f + r = 2 → p % 2 = 0) ∧
  ((p % 4 < 2 ∧ f = s ∧ r = n) ∨ (2 ≤ p % 4 ∧ r = s ∧ f = n))

/-- Induction along the laps of [a, b]. -/
theorem along (P : Nat → Prop) (a b : Nat) (h0 : P a) (hs : ∀ t, a ≤ t → t < b → P t → P (t+1)) :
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

/-- The positions p, the uses F, R, S, N of d, -d, south, north and their counters. A side is used only on laps of the parity of its
counter, and opposite counters add up to the parity of the position. -/
structure Hist (p F R S N cF cR cS cN : Nat → Nat) : Prop where
  lap : ∀ t, Lap (p t) (p (t+1)) (F t) (R t) (S t) (N t)
  stepF : ∀ t, cF (t+1) = cF t + F t
  stepR : ∀ t, cR (t+1) = cR t + R t
  stepS : ∀ t, cS (t+1) = cS t + S t
  stepN : ∀ t, cN (t+1) = cN t + N t
  oddF : ∀ t, F t = 1 → cF t % 2 = t % 2
  oddR : ∀ t, R t = 1 → cR t % 2 = t % 2
  oddS : ∀ t, S t = 1 → cS t % 2 = t % 2
  oddN : ∀ t, N t = 1 → cN t % 2 = t % 2
  horizontal : ∀ t, (cF t + cR t) % 2 = p t % 2
  vertical : ∀ t, (cS t + cN t) % 2 = p t % 2

/-- A counter is constant over laps without use. -/
theorem still {c X : Nat → Nat} (step : ∀ t, c (t+1) = c t + X t) (m n : Nat) (hmn : m ≤ n)
    (h : ∀ t, m ≤ t → t < n → X t = 0) : c n = c m :=
  along (fun t => c t = c m) m n rfl (fun t h1 h2 ih => by
    have := step t
    have := h t h1 h2
    show c (t+1) = c m
    omega) n hmn (Nat.le_refl n)

section Hist
variable {p F R S N cF cR cS cN : Nat → Nat} (H : Hist p F R S N cF cR cS cN)
include H

/-- A cell that does not use d and uses south only at the even lap e stays in its block and has at most one visit, on an even lap. -/
theorem Hist.left (u v e : Nat) (huv : u ≤ v) (he : e % 2 = 0) (closed : p v / 2 % 2 = p u / 2 % 2)
    (zero : ∀ t, u ≤ t → t < v → F t = 0) (even : cF u % 2 = 0) (south : ∀ t, u ≤ t → t < v → S t = 1 → t = e) :
    p v ≤ p u + 1 ∧ ∀ t, u ≤ t → t < v → R t = 1 → t % 2 = 0 := by
  have parity : ∀ t, u ≤ t → t < v → R t = 1 → p t % 2 = t % 2 := fun t h1 h2 g => by
    have := H.oddR t g
    have := H.horizontal t
    have := still H.stepF u t h1 fun s k1 k2 => zero s k1 (by omega)
    omega
  -- G is not left
  have stay : ∀ s n, u ≤ s → s ≤ n → n ≤ v → 2 ≤ p s % 4 → 2 ≤ p n % 4 := fun s n h1 h2 h3 g =>
    along (fun t => 2 ≤ p t % 4) s n g (fun t k1 k2 ih => by
      have ih : 2 ≤ p t % 4 := ih
      obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap t
      have f := zero t (by omega) (by omega)
      have x := parity t (by omega) (by omega)
      have y := south t (by omega) (by omega)
      show 2 ≤ p (t+1) % 4
      omega) n h2 (Nat.le_refl n)
  have step : ∀ t, u ≤ t → t < v → R t = 1 → t % 2 = 0 := fun t h1 h2 g => by
    obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap t
    have f := zero t h1 h2
    have x := parity t h1 h2 g
    have y := south t h1 h2
    refine Classical.byContradiction fun odd => ?_
    -- an odd visit lies in K and leads to G
    have pK : p t % 4 = 1 := by omega
    have up := stay (t+1) v (by omega) h2 (Nat.le_refl v) (by omega)
    have down := stay u t (Nat.le_refl u) h1 (by omega) (by omega)
    omega
  refine ⟨?_, step⟩
  have k := along (fun t => p t = p u ∨ (p t = p u + 1 ∧ p t % 2 = 1)) u v (Or.inl rfl) (fun t h1 h2 ih => by
    obtain ⟨l1, l2, l3, -, -⟩ := H.lap t
    have f := zero t h1 h2
    have x := parity t h1 h2
    have y := step t h1 h2
    show p (t+1) = p u ∨ (p (t+1) = p u + 1 ∧ p (t+1) % 2 = 1)
    omega) v huv (Nat.le_refl v)
  omega

/-- A use changes a counter only if its lap has the parity of the counter, so two uses on laps of equal parity have a third one between
them. Here the lap between is quiet. -/
theorem Hist.north_gap (e : Nat) (quiet : N (e+1) = 0) (use : N (e+2) = 1) : N e = 0 := by
  have a := H.oddN e
  have b := H.oddN (e+2) use
  have c := H.stepN e
  have d : cN (e+2) = cN (e+1) + N (e+1) := H.stepN (e+1)
  obtain ⟨l1, l2, -, -, l5⟩ := H.lap e
  omega

theorem Hist.bound (k : Nat) : F k ≤ 1 ∧ R k ≤ 1 ∧ S k ≤ 1 ∧ N k ≤ 1 := by
  obtain ⟨l1, l2, -, -, l5⟩ := H.lap k
  omega

theorem Hist.mono (m n : Nat) (h : m ≤ n) : p m ≤ p n :=
  along (fun k => p m ≤ p k) m n (Nat.le_refl _) (fun k _ _ ih => by
    obtain ⟨-, -, l3, -, -⟩ := H.lap k
    have ih : p m ≤ p k := ih
    show p m ≤ p (k+1)
    omega) n h (Nat.le_refl n)

/-- The position counts the uses of d and -d. -/
theorem Hist.total (m n : Nat) (h : m ≤ n) : p n + (cF m + cR m) = p m + (cF n + cR n) :=
  along (fun k => p k + (cF m + cR m) = p m + (cF k + cR k)) m n (by omega) (fun k h1 h2 ih => by
    obtain ⟨-, -, l3, -, -⟩ := H.lap k
    have x := H.stepF k
    have y := H.stepR k
    have ih : p k + (cF m + cR m) = p m + (cF k + cR k) := ih
    show p (k+1) + (cF m + cR m) = p m + (cF (k+1) + cR (k+1))
    omega) n h (Nat.le_refl n)

/-- The uses of d and south together have the parity of the units in G. -/
theorem Hist.balance (m n : Nat) (h : m ≤ n) :
    (cF n + cS n + (p n % 4 - 2)) % 2 = (cF m + cS m + (p m % 4 - 2)) % 2 :=
  along (fun k => (cF k + cS k + (p k % 4 - 2)) % 2 = (cF m + cS m + (p m % 4 - 2)) % 2) m n rfl (fun k h1 h2 ih => by
    obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap k
    have x := H.stepF k
    have y := H.stepS k
    have ih : (cF k + cS k + (p k % 4 - 2)) % 2 = (cF m + cS m + (p m % 4 - 2)) % 2 := ih
    have z : (F k + S k + (p (k+1) % 4 - 2)) % 2 = (p k % 4 - 2) % 2 := by
      rw [l3]
      clear x y ih l3
      rcases (show p k % 4 = 0 ∨ p k % 4 = 1 ∨ p k % 4 = 2 ∨ p k % 4 = 3 by omega) with c | c | c | c <;>
        rcases (show F k = 0 ∨ F k = 1 by omega) with f | f <;>
        rcases (show R k = 0 ∨ R k = 1 by omega) with g | g <;> omega
    show (cF (k+1) + cS (k+1) + (p (k+1) % 4 - 2)) % 2 = _
    rw [← ih, x, y]
    generalize p (k+1) % 4 - 2 = w at z ⊢
    generalize p k % 4 - 2 = w' at z ⊢
    clear x y ih l3 l5 l4
    omega) n h (Nat.le_refl n)

/-- The cell H₂ up to a. If a cell uses north and -d at a, its south counter is even there, south is not used before a and d at most at the
even lap e = a - 2, with e+1 quiet, then it is at the start of K at a and has no earlier visit. -/
theorem Hist.at_rest (u e : Nat) (o1 : u ≤ e) (pe : e % 2 = 0) (quiet : N (e+1) = 0) (atN : N (e+2) = 1) (atR : R (e+2) = 1)
    (atS : S (e+2) = 0) (evenS : cS (e+2) % 2 = 0)
    (offS : ∀ k, u ≤ k → k < e+2 → S k = 0) (offF : ∀ k, u ≤ k → k < e+2 → k ≠ e → F k = 0) :
    p u % 4 = 0 ∧ (∀ k, u ≤ k → k < e+2 → F k = 0 ∧ R k = 0) := by
  have pA : p (e+2) % 4 = 0 := by
    have nA := H.oddN _ atN
    have vA := H.vertical (e+2)
    obtain ⟨-, -, -, -, l5⟩ := H.lap (e+2)
    omega
  have Ne := H.north_gap e quiet atN
  have early : ∀ k, u ≤ k → k < e+2 → F k = 0 := fun k h1 h2 => by
    by_cases g : k = e
    · have s := offS e o1 (by omega)
      obtain ⟨-, -, -, -, l5⟩ := H.lap e
      rw [g]
      omega
    · exact offF k h1 h2 g
  -- a position that has moved is not at the start of K
  have moved := along (fun n => p n = p u ∨ p n % 4 ≠ 0) u (e+2) (Or.inl rfl) (fun k h1 h2 ih => by
    obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap k
    have x := early k h1 h2
    have y := offS k h1 h2
    show p (k+1) = p u ∨ p (k+1) % 4 ≠ 0
    omega) (e+2) (by omega) (Nat.le_refl _)
  refine ⟨by omega, fun k h1 h2 => ?_⟩
  have a := H.mono u k h1
  have b := H.mono (k+1) (e+2) (by omega)
  obtain ⟨-, -, l3, -, -⟩ := H.lap k
  omega

/-- The cell H₂ after a. From the start of K at the even lap a, with south used exactly at r < t of parities even and odd and d at most
at q, r, t, the side d is used on both of r, t or on neither, and -d at least twice. -/
theorem Hist.second (a q r t v : Nat) (o3 : a < q) (o4 : q < r) (o5 : r < t) (o6 : t < v)
    (pa : a % 2 = 0) (pq : q % 2 = 1) (start : p a % 4 = 0) (stop : p v % 4 < 2)
    (atR : R a = 1) (Sr : S r = 1) (St : S t = 1)
    (offS : ∀ k, a ≤ k → k < v → k ≠ r → k ≠ t → S k = 0)
    (offF : ∀ k, a ≤ k → k < v → k ≠ q → k ≠ r → k ≠ t → F k = 0) :
    F q = 0 ∧ F r = F t ∧ cR a + 2 ≤ cR v := by
  have rA := H.oddR a atR
  have hA := H.horizontal a
  have bq := H.bound q
  have br := H.bound r
  have bt := H.bound t
  have fQ := still H.stepF a q (by omega) fun k h1 h2 => offF k (by omega) (by omega) (by omega) (by omega) (by omega)
  have Fq : F q = 0 := by
    have := H.oddF q
    omega
  have fR := still H.stepF q r (by omega) fun k h1 h2 => by
    by_cases g : k = q
    · rw [g]; exact Fq
    · exact offF k (by omega) (by omega) g (by omega) (by omega)
  have fT := still H.stepF (r+1) t (by omega) fun k h1 h2 => offF k (by omega) (by omega) (by omega) (by omega) (by omega)
  have fV := still H.stepF (t+1) v (by omega) fun k h1 h2 => offF k (by omega) (by omega) (by omega) (by omega) (by omega)
  have sU := still H.stepS a r (by omega) fun k h1 h2 => offS k (by omega) (by omega) (by omega) (by omega)
  have sT := still H.stepS (r+1) t (by omega) fun k h1 h2 => offS k (by omega) (by omega) (by omega) (by omega)
  have sV := still H.stepS (t+1) v (by omega) fun k h1 h2 => offS k (by omega) (by omega) (by omega) (by omega)
  have fr := H.stepF r
  have ft := H.stepF t
  have sr := H.stepS r
  have st := H.stepS t
  have cf : cF v = cF a + F r + F t := by omega
  have cs : cS v = cS a + 2 := by omega
  clear fQ fR fT fV sU sT sV fr ft sr st offS offF
  have both : F r = F t := by
    have := H.balance a v (by omega)
    omega
  refine ⟨Fq, both, ?_⟩
  have total := H.total a v (by omega)
  have big : p a + 3 ≤ p v := by
    have m1 := H.mono (a+1) r (by omega)
    have m2 := H.mono (r+1) t (by omega)
    have m3 := H.mono (t+1) v (by omega)
    obtain ⟨-, -, a3, -, -⟩ := H.lap a
    obtain ⟨-, -, r3, -, r5⟩ := H.lap r
    obtain ⟨-, -, t3, -, t5⟩ := H.lap t
    have x : p r + 1 ≤ p (r+1) := by clear t5 a3 m1 m2 m3 total; omega
    have y : p t + 1 ≤ p (t+1) := by clear r5 a3 m1 m2 m3 total; omega
    clear r5 t5 r3 t3 total
    omega
  omega

/-- The hypotheses at C. It uses neither d nor south at e and q, elsewhere north comes with d, south is used at most once and on an even
lap, d is first used at a, and the laps of (e, q) other than a and c are quiet. -/
structure DiagonalCorner (u v e a c q : Nat) (p F R S N cF cS : Nat → Nat) : Prop where
  o1 : u ≤ e
  o2 : e + 2 = a
  o3 : a < c
  o4 : c + 2 = q
  o5 : q < v
  pe : e % 2 = 0
  pc : c % 2 = 1
  closed : p v / 2 % 2 = p u / 2 % 2
  barred : ∀ k, k = e ∨ k = q → F k = 0 ∧ S k = 0
  north : ∀ k, u ≤ k → k < v → k ≠ e → k ≠ q → N k = 1 → F k = 1
  even : ∀ k, u ≤ k → k < v → S k = 1 → k % 2 = 0
  once : cS v ≤ cS u + 1
  before : ∀ k, u ≤ k → k < a → F k = 0
  first : F a = 1
  quiet : ∀ k, e < k → k < q → k ≠ a → k ≠ c → F k = 0 ∧ R k = 0 ∧ N k = 0
  twice : cF u + 2 ≤ cF v

variable {u v e a c q : Nat} (K : DiagonalCorner u v e a c q p F R S N cF cS)
include K

/-- Once south has an odd count it is not used again. -/
theorem Hist.spent (s : Nat) (h1 : u ≤ s) (odd : cS s % 2 = 1) :
    ∀ k, s ≤ k → k < v → S k = 0 := by
  have inv := along (fun k => cS k = cS s) s v rfl (fun k k1 k2 ih => by
    obtain ⟨l1, l2, -, -, l5⟩ := H.lap k
    have x := H.stepS k
    have y := H.oddS k
    have z := K.even k (by omega) k2
    have ih : cS k = cS s := ih
    show cS (k+1) = cS s
    omega)
  intro k k1 k2
  have x := H.stepS k
  have y := inv k k1 (by omega)
  have z := inv (k+1) (by omega) k2
  omega

/-- If C is at the start of K just after a and south is spent, d is not used again. This contradicts the two uses of d. -/
theorem Hist.no_start (hp : p (a+1) % 4 = 0) (hs : ∀ k, a+1 ≤ k → k < v → S k = 0) : False := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  have inv := along (fun k => cF k = cF (a+1) ∧ (p k % 4 = 0 ∨ (p k % 4 = 1 ∧ q < k))) (a+1) v ⟨rfl, Or.inl hp⟩
    (fun k k1 k2 ih => by
      obtain ⟨l1, l2, l3, -, l5⟩ := H.lap k
      have x := H.stepF k
      have y := hs k k1 k2
      have z := K.north k (by omega) k2 (by omega)
      show cF (k+1) = cF (a+1) ∧ (p (k+1) % 4 = 0 ∨ (p (k+1) % 4 = 1 ∧ q < k+1))
      omega) v (by omega) (Nat.le_refl v)
  have x := still H.stepF u a (by omega) K.before
  have y := H.stepF a
  have z := K.first
  have w := K.twice
  omega

/-- If C is in K at a, it uses south there and not afterwards. C is then in K at u, and so also at v. -/
theorem Hist.k_start (hp : p a % 4 < 2) :
    S a = 1 ∧ p v % 4 < 2 ∧ ∀ k, a+1 ≤ k → k < v → S k = 0 := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  have Sa : S a = 1 := by
    have first := K.first
    obtain ⟨-, -, -, -, l5⟩ := H.lap a
    omega
  have spend : ∀ k, u ≤ k → k < v → S k = 1 → ∀ n, k+1 ≤ n → n < v → S n = 0 := fun k k1 k2 x => by
    have y := H.oddS k x
    have y' := H.stepS k
    have z := K.even k k1 k2 x
    exact H.spent K (k+1) (by omega) (by omega)
  have none : ∀ k, u ≤ k → k < a → S k = 0 := fun k k1 k2 => by
    refine Classical.byContradiction fun g => ?_
    have b := H.bound k
    have := spend k k1 (by omega) (by omega) a (by omega) (by omega)
    omega
  refine ⟨Sa, ?_, spend a (by omega) (by omega) Sa⟩
  have start : p u % 4 < 2 := Classical.byContradiction fun g => by
    have := along (fun k => 2 ≤ p k % 4) u a (by omega) (fun k k1 k2 ih => by
      obtain ⟨-, -, b3, -, b5⟩ := H.lap k
      have x := none k k1 k2
      have y := K.before k k1 k2
      have ih : 2 ≤ p k % 4 := ih
      show 2 ≤ p (k+1) % 4
      omega) a (by omega) (Nat.le_refl a)
    omega
  have closed := K.closed
  omega

/-- A single visit at a from the start of K would leave the second slot of K, which is not left again. -/
theorem Hist.k_slot (hp : p (a+1) % 4 = 1) (Na : N a = 0) (after : ∀ k, a+1 ≤ k → k < v → S k = 0) : cF v = cF (a+1) := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  have pe := K.pe
  have pc := K.pc
  have na : cN (a+1) % 2 = 0 := by
    have Sa : S a = 1 ∨ S a = 0 := by have := H.bound a; omega
    have first := K.first
    have x := H.vertical (a+1)
    have y := H.stepS a
    have z := H.oddS a
    obtain ⟨-, -, -, -, l5⟩ := H.lap a
    omega
  exact (along (fun k => cF k = cF (a+1) ∧ cN k = cN (a+1) ∧ p k % 4 = 1) (a+1) v ⟨rfl, rfl, hp⟩ (fun k k1 k2 ih => by
    obtain ⟨i1, i2, i3⟩ := ih
    have y := after k k1 k2
    have b := H.bound k
    obtain ⟨-, -, b3, -, b5⟩ := H.lap k
    have Fk : F k = 0 := by omega
    have Nk : N k = 0 := by
      by_cases f : k = q
      · have w := H.oddN k
        omega
      · have z := K.north k (by omega) k2 (by omega) f
        omega
    have x := H.stepF k
    have x' := H.stepN k
    exact ⟨by omega, by omega, by omega⟩) v (by omega) (Nat.le_refl v)).1

/-- From the start of G with south spent, C completes G and stays in K. -/
theorem Hist.k_finish (hp : p (a+1) % 4 = 2) (stop : p v % 4 < 2) (after : ∀ k, a+1 ≤ k → k < v → S k = 0) :
    cF v = cF (a+1) + 2 := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  have inv := along (fun k => (p k % 4 = 2 ∧ cF k = cF (a+1)) ∨ (p k % 4 = 3 ∧ cF k = cF (a+1) + 1) ∨
      (p k % 4 = 0 ∧ cF k = cF (a+1) + 2) ∨ (p k % 4 = 1 ∧ cF k = cF (a+1) + 2 ∧ q < k)) (a+1) v (Or.inl ⟨hp, rfl⟩) (fun k k1 k2 ih => by
    obtain ⟨b1, b2, b3, -, b5⟩ := H.lap k
    have x := H.stepF k
    have y := after k k1 k2
    have z := K.north k (by omega) k2 (by omega)
    show (p (k+1) % 4 = 2 ∧ cF (k+1) = cF (a+1)) ∨ (p (k+1) % 4 = 3 ∧ cF (k+1) = cF (a+1) + 1) ∨
      (p (k+1) % 4 = 0 ∧ cF (k+1) = cF (a+1) + 2) ∨ (p (k+1) % 4 = 1 ∧ cF (k+1) = cF (a+1) + 2 ∧ q < k+1)
    rw [x, b3]
    clear x b3 stop hp
    rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2, i3⟩ <;> omega) v (by omega) (Nat.le_refl v)
  omega

/-- **The K case at a.** C uses d exactly three times and south at a. -/
theorem Hist.k_case (hp : p a % 4 < 2) : cF v = cF u + 3 ∧ S a = 1 := by
  have o1 := K.o1
  have o2 := K.o2
  obtain ⟨Sa, stop, after⟩ := H.k_start K hp
  have first := K.first
  have fA := still H.stepF u a (by omega) K.before
  have sa := H.stepF a
  refine ⟨?_, Sa⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap a
  by_cases g : p (a+1) % 4 = 1
  · have := H.k_slot K g (by omega) after
    have := K.twice
    omega
  · have := H.k_finish K (by omega) stop after
    omega

/-- Let m > q be a lap with position at the end of G or the start of K, and let C end in G, after a visit if it starts there. Then south is
used exactly once on [m, v). After q the K units are at most the uses of south and -d, and -d is used at most as often as south, which
bounds the uses of d. -/
theorem Hist.suffix (m : Nat) (h1 : q < m) (h2 : m ≤ v) (hp : p m % 4 = 3 ∨ p m % 4 = 0) (hv : 2 ≤ p v % 4)
    (adv : p m % 4 = 3 → p m < p v) :
    cS v = cS m + 1 ∧
    ((p m % 4 = 3 ∧ cF m + 2 ≤ cF v ∧ cF v ≤ cF m + 3) ∨ (p m % 4 = 0 ∧ cF m + 1 ≤ cF v ∧ cF v ≤ cF m + 2)) := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have once := K.once
  have low := along (fun k => cS u ≤ cS k) u m (Nat.le_refl _) (fun k _ _ ih => by
    have := H.stepS k
    have ih : cS u ≤ cS k := ih
    show cS u ≤ cS (k+1)
    omega) m (by omega) (Nat.le_refl m)
  -- g counts the K units
  let g : Nat → Nat := fun x => 2 * (x / 4) + (x % 4 - (x % 4 - 2))
  have inv := along (fun k => g (p k) + cS m + cR m ≤ g (p m) + cS k + cR k ∧ cR k + cS m ≤ cR m + cS k ∧
      p k + cF m + cR m = p m + cF k + cR k ∧ p m ≤ p k) m v ⟨Nat.le_refl _, by omega, by omega, Nat.le_refl _⟩ (fun k k1 k2 ih => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := H.lap k
    have x := H.stepF k
    have x' := H.stepR k
    have x'' := H.stepS k
    have z := K.north k (by omega) k2 (by omega) (by omega)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have unit : g (p (k+1)) ≤ g (p k) + S k + R k ∧ R k ≤ S k := by
      show 2 * (p (k+1) / 4) + (p (k+1) % 4 - (p (k+1) % 4 - 2)) ≤ 2 * (p k / 4) + (p k % 4 - (p k % 4 - 2)) + S k + R k ∧ R k ≤ S k
      rw [b3]
      clear x x' x'' i1 i2 i3 i4
      omega
    refine ⟨?_, by omega, by omega, by omega⟩
    show g (p (k+1)) + cS m + cR m ≤ g (p m) + cS (k+1) + cR (k+1)
    omega) v h2 (Nat.le_refl v)
  obtain ⟨i1, i2, i3, i4⟩ := inv
  have i1 : 2 * (p v / 4) + (p v % 4 - (p v % 4 - 2)) + cS m + cR m ≤
    2 * (p m / 4) + (p m % 4 - (p m % 4 - 2)) + cS v + cR v := i1
  omega

/-- **The G case at a.** C uses d three or four times and south once after q. -/
theorem Hist.g_case (hp : 2 ≤ p a % 4) :
    cF u + 3 ≤ cF v ∧ cF v ≤ cF u + 4 ∧ cS (q+1) < cS v := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  have pe := K.pe
  have pc := K.pc
  have first := K.first
  have twice := K.twice
  have fA := still H.stepF u a (by omega) K.before
  have fa := H.stepF a
  have sa := H.stepS a
  have na := H.stepN a
  have va := H.vertical a
  have sEven := H.oddS a
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap a
  have Na : N a = 1 := by omega
  have cNa := H.oddN a Na
  by_cases g : p (a+1) % 4 = 0
  · exact (H.no_start K g (H.spent K (a+1) (by omega) (by omega))).elim
  have pa : p a % 4 = 2 ∧ p (a+1) % 4 = 3 := by omega
  -- the interval starts in G, as north is not used at e
  have Ne : N e = 0 := by
    obtain ⟨b1, b2, -, -, b5⟩ := H.lap e
    have x := H.oddN e
    have y := H.stepN e
    have y' := H.stepN (e+1)
    have z := (K.quiet (e+1) (by omega) (by omega) (by omega) (by omega)).2.2
    rw [show e + 1 + 1 = a by omega] at y'
    omega
  have start : 2 ≤ p u % 4 := Classical.byContradiction fun g => by
    have := along (fun k => p k % 4 < 2) u a (by omega) (fun k k1 k2 ih => by
      obtain ⟨b1, b2, b3, -, b5⟩ := H.lap k
      have y := K.before k k1 k2
      have z : N k = 0 := by
        by_cases f : k = e
        · rw [f]; exact Ne
        · have := K.north k k1 (by omega) f (by omega)
          omega
      have ih : p k % 4 < 2 := ih
      show p (k+1) % 4 < 2
      omega) a (by omega) (Nat.le_refl a)
    omega
  have closed := K.closed
  have endG : 2 ≤ p v % 4 := by omega
  -- from a+1 to c nothing is used
  have quietC := fun k (k1 : a+1 ≤ k) (k2 : k < c) => K.quiet k (by omega) (by omega) (by omega) (by omega)
  have stepP : ∀ k, p (k+1) = p k + (F k + R k) := fun k => by
    obtain ⟨-, -, b3, -, -⟩ := H.lap k
    omega
  have p1 := still (X := fun k => F k + R k) stepP (a+1) c (by omega) fun k k1 k2 => by
    have := quietC k k1 k2
    show F k + R k = 0
    omega
  have f1 := still H.stepF (a+1) c (by omega) fun k k1 k2 => (quietC k k1 k2).1
  have qc := K.quiet (c+1) (by omega) (by omega) (by omega) (by omega)
  have fc := H.stepF c
  have fc' := H.stepF (c+1)
  have nc := H.stepN c
  have nc' := H.stepN (c+1)
  have pc' := stepP (c+1)
  have oc := H.oddN c
  have oq := H.oddN q
  have ec := K.even c (by omega) (by omega)
  have bq := K.barred q (Or.inr rfl)
  have fq := H.stepF q
  rw [show c + 1 + 1 = q by omega] at fc' nc' pc'
  obtain ⟨c1, c2, c3, c4, c5⟩ := H.lap c
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.lap q
  have next : (p (q+1) % 4 = 3 ∧ cF (q+1) = cF u + 1) ∨ (p (q+1) % 4 = 0 ∧ cF (q+1) = cF u + 2) := by
    by_cases Nc : N c = 1
    · have Nq : N q = 0 := by omega
      clear oc oq
      omega
    · clear oc oq
      omega
  have mono := along (fun k => p (q+1) + cF k ≤ p k + cF (q+1) ) (q+1) v (Nat.le_refl _) (fun k _ _ ih => by
    have x := H.stepF k
    have y := stepP k
    have ih : p (q+1) + cF k ≤ p k + cF (q+1) := ih
    show p (q+1) + cF (k+1) ≤ p (k+1) + cF (q+1)
    omega) v (by omega) (Nat.le_refl v)
  have suffix := H.suffix K (q+1) (by omega) (by omega) (by omega) endG (by omega)
  omega

/-- **The count at C.** C uses d three or four times, and south on an even lap ℓ ≥ a. -/
theorem Hist.corner : cF u + 3 ≤ cF v ∧ cF v ≤ cF u + 4 ∧ ∃ l, a ≤ l ∧ l < v ∧ l % 2 = 0 ∧ S l = 1 := by
  have o1 := K.o1
  have o2 := K.o2
  have o3 := K.o3
  have o4 := K.o4
  have o5 := K.o5
  by_cases g : p a % 4 < 2
  · obtain ⟨k1, k2⟩ := H.k_case K g
    exact ⟨by omega, by omega, a, Nat.le_refl a, by omega, K.even a (by omega) (by omega) k2, k2⟩
  · obtain ⟨k1, k2, k3⟩ := H.g_case K (by omega)
    refine ⟨k1, k2, Classical.byContradiction fun no => ?_⟩
    have := still H.stepS (q+1) v (by omega) fun k h1 h2 => by
      refine Classical.byContradiction fun f => ?_
      obtain ⟨b1, b2, -, -, b5⟩ := H.lap k
      have x : S k = 1 := by omega
      exact no ⟨k, by omega, h2, K.even k (by omega) h2 x, x⟩
    omega

end Hist

/-! ## The position at a cell

The declarations of this section up to `pos_closed` are adapted from the private declarations of these names in YPostQ.lean, except that
`count_opposite` and `countAt_cross` are copied from EndpointTests.lean and `side_step` from YEndpointApplications.lean. -/

/-- The position of x on the lap at t: its visit total, shifted so that the residues 0 and 1 belong to the block pairing south
with l. -/
noncomputable def pos (x : Cell) (l : Side) (t : Nat) : Nat :=
  blankVisitTotal t x + (if rS (oddColour x) l = .left then 0 else 2)

private theorem rotor_val : ∀ a : Symbol, (rotorOf a = .left ↔ a.val < 2) ∧ (rotorOf a = .right ↔ 2 ≤ a.val) := by decide

theorem pos_block (x : Cell) (l : Side) (t : Nat) :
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

theorem pos_parity (x : Cell) (l : Side) (t : Nat) : pos x l t % 2 = blankVisitTotal t x % 2 := by
  unfold pos
  split <;> omega

/-- The rotor decides the partner of south. -/
theorem south_partner (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west) :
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

theorem cell_lap (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west) :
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
theorem pos_closed (u v : Nat) (x : Cell) (l : Side)
    (h : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x)) :
    pos x l v / 2 % 2 = pos x l u / 2 % 2 := by
  have a := pos_block x l u
  have b := pos_block x l v
  rw [h] at b
  have c := a.symm.trans b
  omega

/-- The counters of opposite sides add up to the visit total. -/
theorem count_opposite (t : Nat) (X : Cell) (x : Side) :
    countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩ = blankVisitTotal t X := by
  have ns := blankVisitTotal_eq_north_add_south t X
  have ew := blankVisitTotal_eq_count t X
  rw [← countAt_eq, ← countAt_eq] at ns
  cases x <;> simp only [Side.opposite] <;> omega

/-- The history of a cell with respect to a horizontal side satisfies `Hist`. -/
theorem cell_hist (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west) :
    Hist (pos x l) (fun t => ind t 0 ⟨x,l⟩) (fun t => ind t 0 ⟨x,l.opposite⟩) (fun t => ind t 0 ⟨x,Side.south⟩)
      (fun t => ind t 0 ⟨x,Side.north⟩) (fun t => countAt t ⟨x,l⟩) (fun t => countAt t ⟨x,l.opposite⟩)
      (fun t => countAt t ⟨x,Side.south⟩) (fun t => countAt t ⟨x,Side.north⟩) where
  lap := fun t => cell_lap t x l hl
  stepF := fun t => countAt_step t _
  stepR := fun t => countAt_step t _
  stepS := fun t => countAt_step t _
  stepN := fun t => countAt_step t _
  oddF := fun t g => countAt_mod_two_on_gamma t _ ((ind_one_iff t 0 _).mp g)
  oddR := fun t g => countAt_mod_two_on_gamma t _ ((ind_one_iff t 0 _).mp g)
  oddS := fun t g => countAt_mod_two_on_gamma t _ ((ind_one_iff t 0 _).mp g)
  oddN := fun t g => countAt_mod_two_on_gamma t _ ((ind_one_iff t 0 _).mp g)
  horizontal := fun t => (congrArg (· % 2) (count_opposite t x l)).trans (pos_parity x l t).symm
  vertical := fun t => (congrArg (· % 2) (count_opposite t x Side.south)).trans (pos_parity x l t).symm

/-- The two half-edges of an edge have the same counter. -/
theorem countAt_cross (t : Nat) (p : LatticeHalfEdge) : countAt t (cross p) = countAt t p := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_crossConsistent t p

/-- The side d of (2z - I, y) is the side -d of (z, y): the uses and the counters agree. -/
theorem side_step {I z : Int} (hz : z = I-1 ∨ z = I+1) (t : Nat) (y : Int) :
    ind t 0 ⟨(2*z-I,y),linkSide I z⟩ = ind t 0 ⟨(z,y),(linkSide I z).opposite⟩ ∧
    countAt t ⟨(2*z-I,y),linkSide I z⟩ = countAt t ⟨(z,y),(linkSide I z).opposite⟩ := by
  have e : cross ⟨(2*z-I,y),linkSide I z⟩ = ⟨(z,y),(linkSide I z).opposite⟩ := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
    · rw [show 2*z-I = z-1 by omega]
      exact congrArg (fun k : Int => (⟨(k,y),Side.west⟩ : LatticeHalfEdge)) (show z-1+1 = z by omega)
    · rw [show 2*z-I = z+1 by omega]
      exact congrArg (fun k : Int => (⟨(k,y),Side.east⟩ : LatticeHalfEdge)) (show z+1-1 = z by omega)
  rw [← e]
  exact ⟨(ind_cross t 0 _).symm, (countAt_cross t _).symm⟩

private theorem used {t : Nat} {p : LatticeHalfEdge} : ind t 0 p = 1 ↔ OnGamma (lapIter t Parity.blank) p := ind_one_iff t 0 p
private theorem unused {t : Nat} {p : LatticeHalfEdge} : ind t 0 p = 0 ↔ ¬ OnGamma (lapIter t Parity.blank) p := ind_zero_iff t 0 p

private theorem horizontal_sides : ∀ l : Side, (l = Side.east ∨ l = Side.west) →
    l ≠ l.opposite ∧ l ≠ Side.north ∧ Side.south ≠ l.opposite := by
  intro l hl
  rcases hl with rfl | rfl <;> decide

/-! ## H₂ on [u, v) -/

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
  (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
  (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) (I z : Int) (hy : SelectedOnY u v b I z)
  (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3) (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
include hu hv huv h heq hs ha hy hA hB

/-- A visit to H₂ at e+2 forces a single visit to H at q. -/
theorem single_of_second (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    visitCount (lapIter q Parity.blank) (z,1) = 1 := by
  obtain ⟨hq, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, southH, -⟩ := y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  rcases visitCount_cases (lapIter q Parity.blank) (z,1) with g | g | g
  · exact absurd ((southH q ha.2.2.1.1 ha.2.2.1.2.1).mpr rfl) ((visitCount_zero_iff _ _).mp g _)
  · exact g
  · have := (y_three_zero_h_double u v hu hv huv h heq hs b m e q ha I z hy hA hB g).2.2 (e+2) (by omega) (by omega) ha2
    omega

/-- H₂ is at the start of K at u, is not visited before e+2, uses -d at e+2 and at least twice, and uses d on both of t₁, t₄ or on
neither, and on no other lap. -/
theorem second_facts (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    pos (z,2) (linkSide I z) u % 4 = 0 ∧
    (∀ k, u ≤ k → k < e+2 → ind k 0 ⟨(z,2),linkSide I z⟩ = 0 ∧ ind k 0 ⟨(z,2),(linkSide I z).opposite⟩ = 0) ∧
    ind (e+2) 0 ⟨(z,2),(linkSide I z).opposite⟩ = 1 ∧
    ind t₁ 0 ⟨(z,2),linkSide I z⟩ = ind t₄ 0 ⟨(z,2),linkSide I z⟩ ∧
    (∀ k, u ≤ k → k < v → k ≠ t₁ → k ≠ t₄ → ind k 0 ⟨(z,2),linkSide I z⟩ = 0) ∧
    countAt u ⟨(z,2),(linkSide I z).opposite⟩ + 2 ≤ countAt v ⟨(z,2),(linkSide I z).opposite⟩ := by
  have single := single_of_second u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2
  have confined := y_row_two_link_confined u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch
  have arcs := fun k h1 h2 => y_exterior_interior_arcs u v hu hv huv h heq hs b m e q ha I z hy k h1 h2 (z,2) _ (Or.inl ⟨Or.inr rfl, rfl⟩)
  obtain ⟨hq, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨e1, -, pe, -⟩, ⟨-, -, pq, -⟩, -⟩ := ha
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, r1, -, -, r4, -, -, -, south⟩ := sch
  have hm := linkSide_horizontal I z
  obtain ⟨ne1, ne2, ne3⟩ := horizontal_sides _ hm
  have W := cell_hist (z,2) (linkSide I z) hm
  obtain ⟨-, -, sides⟩ := arcs (e+2) (by omega) (by omega) ha2
  have quiet : ind (e+1) 0 ⟨(z,2),Side.north⟩ = 0 := unused.mpr ((visitCount_zero_iff _ _).mp (Classical.byContradiction fun g => by
    have := (arcs (e+1) (by omega) (by omega) (Nat.pos_of_ne_zero g)).1
    omega) _)
  have atR := used.mpr ((sides _).mpr (Or.inr rfl))
  have atN := used.mpr ((sides _).mpr (Or.inl rfl))
  have atF : ind (e+2) 0 ⟨(z,2),linkSide I z⟩ = 0 := unused.mpr fun g => ((sides _).mp g).elim ne2 ne1
  have offS : ∀ k, u ≤ k → k < v → k ≠ t₁ → k ≠ t₄ → ind k 0 ⟨(z,2),Side.south⟩ = 0 := fun k h1 h2 h3 h4 =>
      unused.mpr fun g => by
    rcases (south k h1 h2).1.mp g with x | x | x
    · exact h3 x
    · exact h4 x
    · have := x.2
      omega
  have offF : ∀ k, u ≤ k → k < v → k ≠ e → k ≠ q → k ≠ t₁ → k ≠ t₄ → ind k 0 ⟨(z,2),linkSide I z⟩ = 0 :=
    fun k h1 h2 h3 h4 h5 h6 =>
    unused.mpr fun g => by
      rcases confined k h1 h2 g with x | x | x | x
      · exact h3 x
      · exact h4 x
      · exact h5 x
      · exact h6 x
  have S1 := used.mpr ((south t₁ (by omega) (by omega)).1.mpr (Or.inl rfl))
  have S4 := used.mpr ((south t₄ (by omega) (by omega)).1.mpr (Or.inr (Or.inl rfl)))
  have evenS : countAt (e+2) ⟨(z,2),Side.south⟩ % 2 = 0 := by
    have x : countAt t₁ ⟨(z,2),Side.south⟩ = countAt (e+2) ⟨(z,2),Side.south⟩ :=
      still (c := fun k => countAt k ⟨(z,2),Side.south⟩) W.stepS (e+2) t₁ (by omega) fun k h1 h2 =>
        offS k (by omega) (by omega) (by omega) (by omega)
    have y : countAt t₁ ⟨(z,2),Side.south⟩ % 2 = t₁ % 2 := W.oddS t₁ S1
    omega
  obtain ⟨start, rest⟩ := W.at_rest u e e1 pe quiet atN atR (offS (e+2) (by omega) (by omega) (by omega) (by omega)) evenS
    (fun k h1 h2 => offS k h1 (by omega) (by omega) (by omega))
    (fun k h1 h2 h3 => offF k h1 (by omega) h3 (by omega) (by omega) (by omega))
  have rest : ∀ k, u ≤ k → k < e+2 → ind k 0 ⟨(z,2),linkSide I z⟩ = 0 ∧ ind k 0 ⟨(z,2),(linkSide I z).opposite⟩ = 0 := rest
  have pA : pos (z,2) (linkSide I z) (e+2) = pos (z,2) (linkSide I z) u :=
    still (X := fun k => ind k 0 ⟨(z,2),linkSide I z⟩ + ind k 0 ⟨(z,2),(linkSide I z).opposite⟩)
      (fun k => (W.lap k).2.2.1.trans (Nat.add_assoc _ _ _)) u (e+2) (by omega) fun k h1 h2 => by
        have := rest k h1 h2
        show ind k 0 ⟨(z,2),linkSide I z⟩ + ind k 0 ⟨(z,2),(linkSide I z).opposite⟩ = 0
        omega
  have cA : countAt (e+2) ⟨(z,2),(linkSide I z).opposite⟩ = countAt u ⟨(z,2),(linkSide I z).opposite⟩ :=
    still (c := fun k => countAt k ⟨(z,2),(linkSide I z).opposite⟩) W.stepR u (e+2) (by omega) fun k h1 h2 => (rest k h1 h2).2
  have closed := pos_closed u v (z,2) (linkSide I z) (h.2.1 (z,2))
  obtain ⟨Fq, both, two⟩ := W.second (e+2) q t₁ t₄ v (by omega) o1 (by omega) (by omega) (by omega) pq (by omega) (by omega) atR S1 S4
    (fun k h1 h2 => offS k (by omega) h2) (fun k h1 h2 h3 h4 h5 => offF k (by omega) h2 (by omega) h3 h4 h5)
  have two : countAt (e+2) ⟨(z,2),(linkSide I z).opposite⟩ + 2 ≤ countAt v ⟨(z,2),(linkSide I z).opposite⟩ := two
  refine ⟨start, rest, atR, both, fun k h1 h2 h3 h4 => ?_, by omega⟩
  by_cases g : k < e+2
  · exact (rest k h1 g).1
  · by_cases g' : k = q
    · rw [g']; exact Fq
    · exact offF k h1 h2 (by omega) g' h3 h4

end Interface

end YDiagonal

/-! ## Targets -/

open YDiagonal in
/-- **L for a single visit to H at q.** In the profile (3, 0) let H = (z, 1) have a single visit at q. Then L = (2z - I, 1) has at most one
visit on [u, v). It never uses `linkSide I z`, and a visit is single, on an even lap, and uses the opposite side. -/
theorem y_single_left_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (h1 : visitCount (lapIter q Parity.blank) (z,1) = 1) :
    visitTotal u v (2*z-I,1) ≤ 1 ∧
    (∀ k, u ≤ k → k < v →
      ¬ OnGamma (lapIter k Parity.blank) ⟨(2*z-I,1),linkSide I z⟩ ∧
      (0 < visitCount (lapIter k Parity.blank) (2*z-I,1) → k % 2 = 0 ∧ visitCount (lapIter k Parity.blank) (2*z-I,1) = 1 ∧
        OnGamma (lapIter k Parity.blank) ⟨(2*z-I,1),(linkSide I z).opposite⟩)) := by
  have free := y_single_h_free u v hu hv huv h heq hs b m e q ha I z hy hA hB h1
  have southL := y_three_zero_left_south u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, -, southH, -⟩ := y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, -, -, -, -, -, -, mH, -⟩ := y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
  have symbol := (y_three_post_q_units u v hu hv huv h heq hs b m e q ha I z hy hA hB).1.mp h1
  obtain ⟨-, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨-, -, pe, -⟩, ⟨q1, q2, pq, -⟩, -⟩ := ha
  have hm := linkSide_horizontal I z
  have W := cell_hist (2*z-I,1) (linkSide I z) hm
  have zero : ∀ t, u ≤ t → t < v → ind t 0 ⟨(2*z-I,1),linkSide I z⟩ = 0 := fun t k1 k2 =>
    (side_step hz t 1).1.trans (unused.mpr (free t k1 k2))
  -- the counter of the free side of H is even, as H starts q from an odd symbol and uses d there
  have even : countAt u ⟨(2*z-I,1),linkSide I z⟩ % 2 = 0 := by
    have link := onGamma_mate (lapIter q Parity.blank) (z,1) Side.south
    rw [mH] at link
    have x := countAt_mod_two_on_gamma q _ (link.mpr ((southH q q1 q2).mpr rfl))
    have y := count_opposite q (z,1) (linkSide I z)
    rw [blank_symbol_val_eq_visitTotal_mod_four] at symbol
    have w : countAt q ⟨(2*z-I,1),linkSide I z⟩ = countAt u ⟨(2*z-I,1),linkSide I z⟩ :=
      still (c := fun k => countAt k ⟨(2*z-I,1),linkSide I z⟩) W.stepF u q q1 fun t k1 k2 => zero t k1 (by omega)
    have w' := (side_step hz q 1).2
    omega
  obtain ⟨total, parity⟩ := W.left u v e (Nat.le_of_lt huv) pe (pos_closed u v _ _ (h.2.1 _)) zero even
    fun t k1 k2 g => southL t k1 k2 (used.mp g)
  refine ⟨?_, fun k k1 k2 => ⟨unused.mp (zero k k1 k2), fun g => ?_⟩⟩
  · unfold pos at total
    unfold visitTotal
    omega
  · have o : _ = visitCount (lapIter k Parity.blank) (2*z-I,1) := ind_opp k 0 (2*z-I,1) (linkSide I z)
    have x := zero k k1 k2
    have y := ind_le_one k 0 ⟨(2*z-I,1),(linkSide I z).opposite⟩
    have w : ind k 0 ⟨(2*z-I,1),(linkSide I z).opposite⟩ = 1 := by omega
    exact ⟨parity k k1 k2 w, by omega, used.mp w⟩

open YDiagonal in
/-- **H₂ from a visit at e+2.** In the profile (3, 0) let H₂ = (z, 2) be visited at e+2. Then (z, 1) has a single visit at q. At u the cell
H₂ has an even symbol and pairs south with `linkSide I z`. It is not visited on [u, e+2), and uses `linkSide I z` on no lap or exactly on
t₁ and t₄. -/
theorem y_a_row_two_reduction (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    visitCount (lapIter q Parity.blank) (z,1) = 1 ∧
    (tiling (lapIter u Parity.blank) (z,2)).mate Side.south = linkSide I z ∧
    (lapIter u Parity.blank (z,2)).val % 2 = 0 ∧
    (∀ k, u ≤ k → k < e+2 → visitCount (lapIter k Parity.blank) (z,2) = 0) ∧
    ((∀ k, u ≤ k → k < v → ¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩) ∨
      (∀ k, u ≤ k → k < v → (OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩ ↔ k = t₁ ∨ k = t₄))) := by
  obtain ⟨start, rest, -, both, off, -⟩ :=
    second_facts u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2
  refine ⟨single_of_second u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2, ?_, ?_, fun k h1 h2 => ?_, ?_⟩
  · rcases south_partner u (z,2) _ (linkSide_horizontal I z) with g | g
    · exact g.2
    · omega
  · have := pos_parity (z,2) (linkSide I z) u
    rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega
  · have o : _ = visitCount (lapIter k Parity.blank) (z,2) := ind_opp k 0 (z,2) (linkSide I z)
    have := rest k h1 h2
    omega
  · by_cases g : OnGamma (lapIter t₁ Parity.blank) ⟨(z,2),linkSide I z⟩
    · have g' := used.mp (both.symm.trans (used.mpr g))
      refine Or.inr fun k h1 h2 => ⟨fun c => Classical.byContradiction fun n => ?_, fun c => ?_⟩
      · exact unused.mp (off k h1 h2 (fun x => n (Or.inl x)) fun x => n (Or.inr x)) c
      · rcases c with x | x <;> rw [x]
        · exact g
        · exact g'
    · have g' := unused.mp (both.symm.trans (unused.mpr g))
      refine Or.inl fun k h1 h2 => ?_
      by_cases x : k = t₁
      · rw [x]; exact g
      · by_cases y : k = t₄
        · rw [y]; exact g'
        · exact unused.mp (off k h1 h2 x y)

open YDiagonal in
/-- **The count at C from a visit to H₂ at e+2.** In the profile (3, 0) let (z, 2) be visited at e+2. The side of (z, 2) towards
C = (2z - I, 2) has weight 3 or 4, and (2z - I, 1) uses north on an even lap ℓ with e+2 ≤ ℓ < v. -/
theorem y_a_diagonal_count (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    3 ≤ edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ ∧
    edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ ≤ 4 ∧
    ∃ ℓ, e+2 ≤ ℓ ∧ ℓ < v ∧ ℓ % 2 = 0 ∧
      OnGamma (lapIter ℓ Parity.blank) ⟨(2*z-I,1),Side.north⟩ := by
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, sch⟩ := y_three_post_q_schedule u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, rest, atR, -, -, two⟩ :=
    second_facts u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2
  have single := single_of_second u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2
  obtain ⟨totL, lapL⟩ := y_single_left_bound u v hu hv huv h heq hs b m e q ha I z hy hA hB single
  have diagonal := y_single_diagonal_sides u v hu hv huv h heq hs b m e q ha I z hy hA hB single
  obtain ⟨hq, hv7, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, quietC⟩ := y_h_exterior_window u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨e1, -, pe, -⟩, -⟩ := ha
  have hm := linkSide_horizontal I z
  have D := cell_hist (2*z-I,2) (linkSide I z) hm
  -- the lower side of C is the upper side of L
  have low : ∀ t, ind t 0 ⟨(2*z-I,2),Side.south⟩ = ind t 0 ⟨(2*z-I,1),Side.north⟩ := fun t => ind_cross t 0 ⟨(2*z-I,1),Side.north⟩
  have lowC : ∀ t, countAt t ⟨(2*z-I,2),Side.south⟩ = countAt t ⟨(2*z-I,1),Side.north⟩ :=
    fun t => countAt_cross t ⟨(2*z-I,1),Side.north⟩
  have once : countAt v ⟨(2*z-I,2),Side.south⟩ ≤ countAt u ⟨(2*z-I,2),Side.south⟩ + 1 := by
    have x : countAt u ⟨(2*z-I,1),Side.north⟩ + countAt u ⟨(2*z-I,1),Side.south⟩ = _ := count_opposite u (2*z-I,1) Side.north
    have y : countAt v ⟨(2*z-I,1),Side.north⟩ + countAt v ⟨(2*z-I,1),Side.south⟩ = _ := count_opposite v (2*z-I,1) Side.north
    have w := countAt_mono (Nat.le_of_lt huv) ⟨(2*z-I,1),Side.south⟩
    have w' := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (2*z-I,1)
    rw [lowC, lowC]
    omega
  have quiet : ∀ k, e < k → k < q → k ≠ e+2 → k ≠ e+5 → ∀ s : Side, ind k 0 ⟨(2*z-I,2),s⟩ = 0 := fun k h1 h2 h3 h4 s =>
    unused.mpr ((visitCount_zero_iff _ _).mp (quietC k h1 h2 h3 h4) s)
  have K : DiagonalCorner u v e (e+2) (e+5) q (pos (2*z-I,2) (linkSide I z)) (fun t => ind t 0 ⟨(2*z-I,2),linkSide I z⟩)
      (fun t => ind t 0 ⟨(2*z-I,2),(linkSide I z).opposite⟩) (fun t => ind t 0 ⟨(2*z-I,2),Side.south⟩)
      (fun t => ind t 0 ⟨(2*z-I,2),Side.north⟩) (fun t => countAt t ⟨(2*z-I,2),linkSide I z⟩)
      (fun t => countAt t ⟨(2*z-I,2),Side.south⟩) := {
    o1 := e1
    o2 := rfl
    o3 := by omega
    o4 := by omega
    o5 := by omega
    pe := pe
    pc := by omega
    closed := pos_closed u v _ _ (h.2.1 _)
    barred := fun k g => by
      have x := (diagonal k (by omega) (by omega)).1 g
      exact ⟨unused.mpr x.1, unused.mpr x.2⟩
    north := fun k h1 h2 h3 h4 g => used.mpr ((diagonal k h1 h2).2 h3 h4 (used.mp g))
    even := fun k h1 h2 g => ((lapL k h1 h2).2 (Nat.pos_of_ne_zero fun c =>
      (visitCount_zero_iff _ _).mp c _ (used.mp ((low k).symm.trans g)))).1
    once := once
    before := fun k h1 h2 => (side_step hz k 2).1.trans (rest k h1 h2).2
    first := (side_step hz (e+2) 2).1.trans atR
    quiet := fun k h1 h2 h3 h4 => ⟨quiet k h1 h2 h3 h4 _, quiet k h1 h2 h3 h4 _, quiet k h1 h2 h3 h4 _⟩
    twice := by
      show countAt u ⟨(2*z-I,2),linkSide I z⟩ + 2 ≤ countAt v ⟨(2*z-I,2),linkSide I z⟩
      rw [(side_step hz u 2).2, (side_step hz v 2).2]
      exact two }
  obtain ⟨lo, hi, l, l1, l2, l3, l4⟩ := D.corner K
  have lo : countAt u ⟨(2*z-I,2),linkSide I z⟩ + 3 ≤ countAt v ⟨(2*z-I,2),linkSide I z⟩ := lo
  have hi : countAt v ⟨(2*z-I,2),linkSide I z⟩ ≤ countAt u ⟨(2*z-I,2),linkSide I z⟩ + 4 := hi
  rw [(side_step hz u 2).2, (side_step hz v 2).2] at lo hi
  unfold edgeWeight
  exact ⟨by omega, by omega, l, l1, l2, l3, used.mp ((low l).symm.trans l4)⟩

end TurmiteLean.Highways.PlateauBoundary
