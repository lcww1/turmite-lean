import TurmiteLean.Highways.PlateauEighteenLap.F1WFive

/-!
# The uses of J when the link V-J has weight four and the heavy neighbour has no outward use

**General helpers.** All helpers are private. The first section has small finite tables of rotors and symbols, and statements on
sequences of natural numbers. `chronology` is one of these: it assumes the listed relations and mentions no stage. The second
section concerns counters and visit totals of the actual blank history at an arbitrary cell. None of these assumes a pair of
returns or the case F1. `J_lap` fixes the cell J, but it assumes neither of them.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return
data. The conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`) and the link V-J has weight w = 4, for both tables of that case and both physical orientations b. It is not
shown that a pair, the weight 4 or any of the schedules below occurs, or that none does. No periodicity of the history is
assumed, and no stage is evaluated.

**Notation.** As in `F1JUnits`: m = `pairSide b` points from O to X, J lies above P, and V lies between U and J. The inward
side of J is the link V-J, and o is the weight of its outward side m. L is the lap of the single visit to P, and
e = `lap18 u p E` is the lap of the exceptional offset E, which is 0 or 3. All laps are absolute and lie in [u, v).

**F1 results.**
* `f1_w_four_j`: J is on the return mask and starts at u in the other block with an even symbol. o is 1, and J has five units,
  two in the block b and three in the other block.
* `f1_w_four_order`: for every such E and L there are laps a < d < L < f and an outward lap n with d < n < f. The inward side
  is used exactly at a, d, L, f, the north side at a, d, n, f, the south side at L and the outward side at n. The laps a, L, n
  are even and d, f are odd. Either n = L, which is then the only double visit, or n = e with E = 0 and no visit is double.
* `f1_w_four_profile`: all of this with common witnesses.
If n = L, then E is not determined. If n ≠ L, then the order of n and L is left open.

**Argument.** The south weight 1 and the inward weight 4 have different parities, which gives the mask and the block at u. Five
units between equal rotors make the symbol at u even. So the number of units of J before a lap visiting J, counted from u, determines the
block of that lap: b for 2 and 3, the other block for 0, 1 and 4. The south side is used only at L, in the block b. Hence each
visit in the other block is one north-inward visit, and these visits are a, d and f. The two units of the block b are the
south-inward one at L and one north-outward one at n. The counters of the inward and north sides grow by one between successive
uses, and the counter of a used side has the parity of the lap. As L is even, this gives all parities.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The start and the units of J for w = 4. -/
def F1WFourJ18 (u v : Nat) (b : Rotor) : Prop :=
  let x := cellJ18 b
  returnMask u v x ∧ rotorOf (lapIter u Parity.blank x) = otherBlock b ∧
    (lapIter u Parity.blank x).val % 2 = 0 ∧ o18 u v b = 1 ∧ visitTotal u v x = 5 ∧
    blockUnits u v x b = 2 ∧ blockUnits u v x (otherBlock b) = 3

/-- The laps of J for w = 4: a, d, f are the visits in the other block, L is the south use and n the outward use. All uses of
the four sides, the double visit and the blocks are given in terms of these laps. -/
def F1JOrder18 (u v p : Nat) (b : Rotor) (E L a d n f : Nat) : Prop :=
  let x := cellJ18 b
  let m := pairSide b
  u + 3 ≤ a ∧ a < d ∧ d < L ∧ L < f ∧ d < n ∧ n < f ∧ f < v ∧
    a % 2 = 0 ∧ d % 2 = 1 ∧ L % 2 = 0 ∧ n % 2 = 0 ∧ f % 2 = 1 ∧
    (n = L ∨ (n = lap18 u p E ∧ E = 0 ∧ n ≠ L)) ∧
    ∀ j, u ≤ j → j < v →
      let σ := lapIter j Parity.blank
      (OnGamma σ ⟨x,m.opposite⟩ ↔ j = a ∨ j = d ∨ j = L ∨ j = f) ∧
      (OnGamma σ ⟨x,Side.north⟩ ↔ j = a ∨ j = d ∨ j = n ∨ j = f) ∧
      (OnGamma σ ⟨x,Side.south⟩ ↔ j = L) ∧
      (OnGamma σ ⟨x,m⟩ ↔ j = n) ∧
      (visitCount σ x = 2 ↔ j = L ∧ n = L) ∧
      (0 < visitCount σ x → (rotorOf (σ x) = b ↔ j = L ∨ j = n))

/-! ## Finite tables and sequences -/

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

private theorem other_ne (b : Rotor) : b ≠ otherBlock b := by cases b <;> decide

/-- Five units between equal rotors start from an even symbol. -/
private theorem five_even : ∀ a c : Symbol, rotorOf c = rotorOf a → c.val = (a.val + 5) % 4 → a.val % 2 = 0 := by
  decide

/-- From an even symbol of the other block, the block b is reached after two or three units modulo four. -/
private theorem block_table (b : Rotor) : ∀ a c : Symbol, rotorOf a = otherBlock b → a.val % 2 = 0 →
    (rotorOf c = b ↔ 2 ≤ (c.val + 4 - a.val) % 4) := by
  cases b <;> decide

/-- A sequence that is at most r at u and exceeds r later passes r at some step. -/
private theorem crossing (T : Nat → Nat) (u r n : Nat) (h0 : T u ≤ r) (h1 : r < T (u+n)) :
    ∃ j, u ≤ j ∧ j < u + n ∧ T j ≤ r ∧ r < T (j+1) := by
  induction n with
  | zero => exact absurd h1 (Nat.not_lt.mpr h0)
  | succ n ih =>
    by_cases k : r < T (u+n)
    · obtain ⟨j, a1, a2, a3⟩ := ih k
      exact ⟨j, a1, by omega, a3⟩
    · exact ⟨u+n, by omega, by omega, Nat.le_of_not_lt k, h1⟩

private theorem mono_from (T : Nat → Nat) (u v : Nat) (h : ∀ j, u ≤ j → j < v → T j ≤ T (j+1)) (i : Nat) (hi : u ≤ i)
    (n : Nat) (hn : i + n ≤ v) : T i ≤ T (i+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (by omega)) (h (i+n) (by omega) (by omega))

/-- The table of one step from its position: no use, an outer visit at a, d or f, or a visit of the middle block at L or n.
Here i, o, t, s are the four bits and c is the residue that gives the block. -/
private theorem step_table {j a d L n f i o t s c : Nat} (ad : a < d) (dL : d < L) (Lf : L < f) (dn : d < n) (nf : n < f)
    (h : (i = 0 ∧ o = 0 ∧ t = 0 ∧ s = 0 ∧ j ≠ a ∧ j ≠ d ∧ j ≠ L ∧ j ≠ n ∧ j ≠ f) ∨
      ((j = a ∨ j = d ∨ j = f) ∧ i = 1 ∧ o = 0 ∧ t = 1 ∧ s = 0 ∧ c < 2) ∨
      (j = L ∧ n = L ∧ i = 1 ∧ o = 1 ∧ t = 1 ∧ s = 1 ∧ 2 ≤ c) ∨
      (j = L ∧ n ≠ L ∧ i = 1 ∧ o = 0 ∧ t = 0 ∧ s = 1 ∧ 2 ≤ c) ∨
      (j = n ∧ n ≠ L ∧ i = 0 ∧ o = 1 ∧ t = 1 ∧ s = 0 ∧ 2 ≤ c)) :
    (i = 1 ↔ j = a ∨ j = d ∨ j = L ∨ j = f) ∧ (t = 1 ↔ j = a ∨ j = d ∨ j = n ∨ j = f) ∧
      (o = 1 ↔ j = n) ∧ (t + s = 2 ↔ j = L ∧ n = L) ∧ (0 < t + s → (2 ≤ c ↔ j = L ∨ j = n)) := by
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A step with a use whose total lies within the step i is i itself. -/
private theorem same_step (T : Nat → Nat) (u v : Nat) (mono : ∀ i j, u ≤ i → i ≤ j → j ≤ v → T i ≤ T j) (i j : Nat)
    (h1 : u ≤ i) (h2 : i < v) (h3 : u ≤ j) (h4 : j < v) (h5 : T i ≤ T j) (h6 : T j < T (i+1)) (h7 : T j < T (j+1)) :
    j = i := by
  rcases Nat.lt_trichotomy j i with k | k | k
  · have := mono (j+1) i (by omega) k (by omega)
    omega
  · exact k
  · have := mono (i+1) j (by omega) k (by omega)
    omega

/-- The bits of a step in the outer block and of a step in the middle block other than L, where s is zero. -/
private theorem step_bits {i o t s c : Nat} (sum : i + o = t + s) (block : (2 ≤ c ∧ i = s) ∨ (c < 2 ∧ o = s)) (hs : s = 0) :
    (c < 2 → o = 0 ∧ i = t) ∧ (2 ≤ c → i = 0 ∧ o = t) := by
  omega

/-- **Five units with one south use in the middle block: the laps.** I, O, N, S are the bits of two pairs of opposite sides,
T is the running total, and the block of a step is read from T modulo four. If S is used once, at L in the middle block, and
the total is five, then there are steps a < d < f at the totals 0, 1 and 4, and a step n between d and f that uses O. -/
private theorem chronology_laps (u v L : Nat) (T I O N S : Nat → Nat) (huv : u ≤ v)
    (step : ∀ j, u ≤ j → j < v → T (j+1) = T j + (N j + S j))
    (sum : ∀ j, u ≤ j → j < v → I j + O j = N j + S j)
    (bit : ∀ j, u ≤ j → j < v → I j ≤ 1 ∧ O j ≤ 1 ∧ N j ≤ 1)
    (block : ∀ j, u ≤ j → j < v →
      (2 ≤ (T j - T u) % 4 ∧ I j = S j) ∨ ((T j - T u) % 4 < 2 ∧ O j = S j))
    (double : ∀ j, u ≤ j → j < v → N j + S j = 2 → (T j - T u) % 2 = 0)
    (south : ∀ j, u ≤ j → j < v → (j = L → S j = 1) ∧ (j ≠ L → S j = 0))
    (hL : u ≤ L) (hLv : L < v) (mid : 2 ≤ (T L - T u) % 4) (total : T v = T u + 5) :
    ∃ a d n f, u ≤ a ∧ a < d ∧ d < L ∧ L < f ∧ d < n ∧ n < f ∧ f < v ∧
      (T a = T u ∧ T (a+1) = T u + 1) ∧ (T d = T u + 1 ∧ T (d+1) = T u + 2) ∧ (T f = T u + 4 ∧ T (f+1) = T u + 5) ∧
      N n = 1 ∧ O n = 1 ∧
      ((n = L ∧ T L = T u + 2) ∨ (L < n ∧ T L = T u + 2 ∧ T n = T u + 3 ∧ N L = 0) ∨
        (n < L ∧ T n = T u + 2 ∧ T L = T u + 3 ∧ N L = 0)) := by
  have mono : ∀ i j, u ≤ i → i ≤ j → j ≤ v → T i ≤ T j := fun i j h1 h2 h3 => by
    have k := mono_from T u v (fun j a1 a2 => by have := step j a1 a2; omega) i h1 (j-i) (by omega)
    rwa [Nat.add_sub_cancel' h2] at k
  have pass : ∀ r, T u ≤ r → r < T u + 5 → ∃ j, u ≤ j ∧ j < v ∧ T j ≤ r ∧ r < T (j+1) := fun r h1 h2 => by
    have k := crossing T u r (v-u) h1 (by rw [Nat.add_sub_cancel' huv]; omega)
    rwa [Nat.add_sub_cancel' huv] at k
  have low : ∀ j, u ≤ j → j < v → T u ≤ T j ∧ T (j+1) ≤ T u + 5 := fun j h1 h2 =>
    ⟨mono u j (Nat.le_refl u) h1 (by omega), by rw [← total]; exact mono (j+1) v (by omega) h2 (Nat.le_refl v)⟩
  -- a step in the outer block with a use is a single north-inward one
  have outer : ∀ j, u ≤ j → j < v → (T j - T u) % 4 < 2 → S j = 0 ∧ O j = 0 ∧ I j = N j := fun j h1 h2 h3 => by
    have ne : j ≠ L := fun e => by rw [e] at h3; omega
    have := (south j h1 h2).2 ne
    have := sum j h1 h2
    rcases block j h1 h2 with ⟨k, -⟩ | ⟨-, k⟩ <;> omega
  -- a step in the middle block other than L is a single north-outward one
  have inner : ∀ j, u ≤ j → j < v → 2 ≤ (T j - T u) % 4 → j ≠ L → S j = 0 ∧ I j = 0 ∧ O j = N j := fun j h1 h2 h3 ne => by
    have := (south j h1 h2).2 ne
    have := sum j h1 h2
    rcases block j h1 h2 with ⟨-, k⟩ | ⟨k, -⟩ <;> omega
  -- the lap L
  have sL := (south L hL hLv).1 rfl
  have tL := step L hL hLv
  have qL := sum L hL hLv
  have bL := bit L hL hLv
  have lL := low L hL hLv
  have dL := double L hL hLv
  have iL : I L = 1 := by rcases block L hL hLv with ⟨-, k⟩ | ⟨k, -⟩ <;> omega
  -- the laps a, d, f
  obtain ⟨a, a1, a2, a3, a4⟩ := pass (T u) (by omega) (by omega)
  have la := low a a1 a2
  have oa := outer a a1 a2 (by omega)
  have ba := bit a a1 a2
  have ta := step a a1 a2
  obtain ⟨d, d1, d2, d3, d4⟩ := pass (T u + 1) (by omega) (by omega)
  have ld := low d d1 d2
  have od := outer d d1 d2 (by omega)
  have bd := bit d d1 d2
  have td := step d d1 d2
  obtain ⟨f, f1, f2, f3, f4⟩ := pass (T u + 4) (by omega) (by omega)
  have lf := low f f1 f2
  have bf := bit f f1 f2
  have tf := step f f1 f2
  have df := double f f1 f2
  have ef : T f = T u + 4 := by
    have := south f f1 f2
    omega
  have of := outer f f1 f2 (by omega)
  -- the outward lap n
  have hn : ∃ n, u ≤ n ∧ n < v ∧ N n = 1 ∧ O n = 1 ∧
      ((n = L ∧ T L = T u + 2) ∨ (n ≠ L ∧ T L = T u + 2 ∧ T n = T u + 3 ∧ N L = 0) ∨
        (n ≠ L ∧ T n = T u + 2 ∧ T L = T u + 3 ∧ N L = 0)) := by
    by_cases two : N L = 1
    · exact ⟨L, hL, hLv, two, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · by_cases first : T L = T u + 2
      · obtain ⟨n, n1, n2, n3, n4⟩ := pass (T u + 3) (by omega) (by omega)
        have ne : n ≠ L := fun e => by rw [e] at n4; omega
        have := (south n n1 n2).2 ne
        have := bit n n1 n2
        have := step n n1 n2
        have := inner n n1 n2 (by omega) ne
        exact ⟨n, n1, n2, by omega, by omega, Or.inr (Or.inl ⟨ne, first, by omega, by omega⟩)⟩
      · obtain ⟨n, n1, n2, n3, n4⟩ := pass (T u + 2) (by omega) (by omega)
        have ne : n ≠ L := fun e => by rw [e] at n3; omega
        have := (south n n1 n2).2 ne
        have := bit n n1 n2
        have := step n n1 n2
        have := inner n n1 n2 (by omega) ne
        exact ⟨n, n1, n2, by omega, by omega, Or.inr (Or.inr ⟨ne, by omega, by omega, by omega⟩)⟩
  obtain ⟨n, n1, n2, n3, n4, hn⟩ := hn
  have tn := step n n1 n2
  have qn := sum n n1 n2
  have ad : a < d := Nat.lt_of_not_le fun k => by have := mono d a d1 k (by omega); omega
  have dl : d < L := Nat.lt_of_not_le fun k => by have := mono L d hL k (by omega); omega
  have lf' : L < f := Nat.lt_of_not_le fun k => by have := mono f L f1 k (by omega); omega
  have dn : d < n := Nat.lt_of_not_le fun k => by have := mono n d n1 k (by omega); omega
  have nf : n < f := Nat.lt_of_not_le fun k => by have := mono f n f1 k (by omega); omega
  refine ⟨a, d, n, f, a1, ad, dl, lf', dn, nf, f2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨ef, by omega⟩, n3, n4, ?_⟩
  rcases hn with k | ⟨-, k1, k2, k3⟩ | ⟨-, k1, k2, k3⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl ⟨Nat.lt_of_not_le fun k => by have := mono n L n1 k (by omega); omega, k1, k2, k3⟩)
  · exact Or.inr (Or.inr ⟨Nat.lt_of_not_le fun k => by have := mono L n hL k (by omega); omega, k1, k2, k3⟩)

/-- **The full table.** With the assumptions of `chronology_laps`, the steps a, d, f, L and n carry all uses. -/
private theorem chronology (u v L : Nat) (T I O N S : Nat → Nat) (huv : u ≤ v)
    (step : ∀ j, u ≤ j → j < v → T (j+1) = T j + (N j + S j))
    (sum : ∀ j, u ≤ j → j < v → I j + O j = N j + S j)
    (bit : ∀ j, u ≤ j → j < v → I j ≤ 1 ∧ O j ≤ 1 ∧ N j ≤ 1)
    (block : ∀ j, u ≤ j → j < v →
      (2 ≤ (T j - T u) % 4 ∧ I j = S j) ∨ ((T j - T u) % 4 < 2 ∧ O j = S j))
    (double : ∀ j, u ≤ j → j < v → N j + S j = 2 → (T j - T u) % 2 = 0)
    (south : ∀ j, u ≤ j → j < v → (j = L → S j = 1) ∧ (j ≠ L → S j = 0))
    (hL : u ≤ L) (hLv : L < v) (mid : 2 ≤ (T L - T u) % 4) (total : T v = T u + 5) :
    ∃ a d n f, u ≤ a ∧ a < d ∧ d < L ∧ L < f ∧ d < n ∧ n < f ∧ f < v ∧
      T a = T u ∧ T d = T u + 1 ∧ T f = T u + 4 ∧
      ((n = L ∧ T L = T u + 2) ∨ (L < n ∧ T L = T u + 2 ∧ T n = T u + 3) ∨
        (n < L ∧ T n = T u + 2 ∧ T L = T u + 3)) ∧
      ∀ j, u ≤ j → j < v →
        (I j = 1 ↔ j = a ∨ j = d ∨ j = L ∨ j = f) ∧ (N j = 1 ↔ j = a ∨ j = d ∨ j = n ∨ j = f) ∧
        (O j = 1 ↔ j = n) ∧ (N j + S j = 2 ↔ j = L ∧ n = L) ∧
        (0 < N j + S j → (2 ≤ (T j - T u) % 4 ↔ j = L ∨ j = n)) := by
  have mono : ∀ i j, u ≤ i → i ≤ j → j ≤ v → T i ≤ T j := fun i j h1 h2 h3 => by
    have k := mono_from T u v (fun j a1 a2 => by have := step j a1 a2; omega) i h1 (j-i) (by omega)
    rwa [Nat.add_sub_cancel' h2] at k
  obtain ⟨a, d, n, f, ua, ad, dL, Lf, dn, nf, fv, ⟨Ta, Ta'⟩, ⟨Td, Td'⟩, ⟨Tf, Tf'⟩, Nn, On, hn⟩ :=
    chronology_laps u v L T I O N S huv step sum bit block double south hL hLv mid total
  have used : ∀ z, u ≤ z → z < v → T z < T (z+1) → N z + S z ≠ 0 := fun z h1 h2 h3 => by
    have := step z h1 h2
    omega
  have un : u ≤ n := by omega
  have nv : n < v := by omega
  have usen : N n + S n ≠ 0 := by omega
  have useL : N L + S L ≠ 0 := by
    have := (south L hL hLv).1 rfl
    omega
  have tL := step L hL hLv
  have tn := step n un nv
  have sL := (south L hL hLv).1 rfl
  refine ⟨a, d, n, f, ua, ad, dL, Lf, dn, nf, fv, Ta, Td, Tf, ?_, fun j h1 h2 => ?_⟩
  · rcases hn with k | ⟨k, k1, k2, -⟩ | ⟨k, k1, k2, -⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k, k1, k2⟩)
    · exact Or.inr (Or.inr ⟨k, k1, k2⟩)
  · have qj := sum j h1 h2
    have sj := south j h1 h2
    refine step_table ad dL Lf dn nf ?_
    by_cases use : N j + S j = 0
    · refine Or.inl ⟨by omega, by omega, by omega, by omega, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
        subst e
      · exact used _ h1 h2 (by omega) use
      · exact used _ h1 h2 (by omega) use
      · exact useL use
      · exact usen use
      · exact used _ h1 h2 (by omega) use
    · have tj : T j < T (j+1) := by rw [step j h1 h2]; omega
      have lo := mono u j (Nat.le_refl u) h1 (by omega)
      have hi := mono (j+1) v (by omega) h2 (Nat.le_refl v)
      have bj := bit j h1 h2
      have same := fun z hz hz' k k' => same_step T u v mono z j hz hz' h1 h2 k k' tj
      by_cases e : j = L
      · subst e
        rcases hn with ⟨e, k⟩ | ⟨k, k1, -, k2⟩ | ⟨k, -, k1, k2⟩
        · rw [e] at Nn On
          exact Or.inr (Or.inr (Or.inl ⟨rfl, e, by omega, On, Nn, sL, mid⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.ne_of_gt k, by
            rcases block j h1 h2 with ⟨-, r⟩ | ⟨r, -⟩ <;> omega, by
            rcases block j h1 h2 with ⟨-, r⟩ | ⟨r, -⟩ <;> omega, k2, sL, mid⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.ne_of_lt k, by
            rcases block j h1 h2 with ⟨-, r⟩ | ⟨r, -⟩ <;> omega, by
            rcases block j h1 h2 with ⟨-, r⟩ | ⟨r, -⟩ <;> omega, k2, sL, mid⟩)))
      · have s0 := sj.2 e
        have bits := step_bits qj (block j h1 h2) s0
        have one : N j = 1 := by omega
        by_cases low : T j < T u + 2
        · have r := bits.1 (by omega)
          refine Or.inr (Or.inl ⟨?_, r.2.trans one, r.1, one, s0, by omega⟩)
          by_cases k : T j = T u
          · exact Or.inl (same a ua (by omega) (by omega) (by omega))
          · exact Or.inr (Or.inl (same d (by omega) (by omega) (by omega) (by omega)))
        · by_cases high : T j = T u + 4
          · have r := bits.1 (by omega)
            exact Or.inr (Or.inl ⟨Or.inr (Or.inr (same f (by omega) fv (by omega) (by omega))),
              r.2.trans one, r.1, one, s0, by omega⟩)
          · have r := bits.2 (by omega)
            have notL : ¬ (T L ≤ T j ∧ T j < T (L+1)) := fun k => e (same L hL hLv k.1 k.2)
            have en : j = n := by
              rcases hn with ⟨k, k1⟩ | ⟨k, k1, k2, k3⟩ | ⟨k, k1, k2, k3⟩
              · subst k
                exact absurd ⟨by omega, by omega⟩ notL
              · exact same n un nv (by omega) (by omega)
              · exact same n un nv (by omega) (by omega)
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨en, fun k => e (en.trans k), r.1, r.2.trans one, one, s0, by omega⟩)))

/-! ## Counters of the actual blank history -/

/-- The counter of a side that is used in [u, v) exactly at z. -/
private theorem countAt_once (u v z : Nat) (q : LatticeHalfEdge)
    (h : ∀ j, u ≤ j → j < v → (OnGamma (lapIter j Parity.blank) q ↔ j = z)) (hz : u ≤ z) (n : Nat) (hn : u + n ≤ v) :
    (u + n ≤ z → countAt (u+n) q = countAt u q) ∧ (z < u + n → countAt (u+n) q = countAt u q + 1) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun k => absurd hz (Nat.not_le.mpr k)⟩
  | succ n ih =>
    have e : countAt (u+(n+1)) q = countAt (u+n) q + ind (u+n) 0 q := countAt_step (u+n) q
    have i := ih (by omega)
    have g := h (u+n) (by omega) (by omega)
    by_cases k : u + n = z
    · have := (ind_one_iff (u+n) 0 q).mpr (g.mpr k)
      omega
    · have := (ind_zero_iff (u+n) 0 q).mpr (mt g.mp k)
      omega

/-- From u on, the counters of two opposite sides grow together as the visit total. -/
private theorem countAt_opposite (u : Nat) (x : Cell) (s : Side) (n : Nat) :
    countAt (u+n) ⟨x,s⟩ + countAt (u+n) ⟨x,s.opposite⟩ + blankVisitTotal u x =
      countAt u ⟨x,s⟩ + countAt u ⟨x,s.opposite⟩ + blankVisitTotal (u+n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : countAt (u+(n+1)) ⟨x,s⟩ = countAt (u+n) ⟨x,s⟩ + ind (u+n) 0 ⟨x,s⟩ := countAt_step (u+n) _
    have e2 : countAt (u+(n+1)) ⟨x,s.opposite⟩ = countAt (u+n) ⟨x,s.opposite⟩ + ind (u+n) 0 ⟨x,s.opposite⟩ :=
      countAt_step (u+n) _
    have e3 : blankVisitTotal (u+(n+1)) x = blankVisitTotal (u+n) x + visitCount (lapIter (u+n) Parity.blank) x :=
      PlateauSixLap.blankVisitTotal_succ (u+n) x
    have e4 : ind (u+n) 0 ⟨x,s⟩ + ind (u+n) 0 ⟨x,s.opposite⟩ = visitCount (lapIter (u+n) Parity.blank) x :=
      ind_opp (u+n) 0 x s
    omega

/-- If the side opposite to s is used in [u, v) exactly at z, a use of s at j has the parity of the counter of s at u plus the
visits from u to j, without the one at z if that is earlier. -/
private theorem use_parity (u v z : Nat) (x : Cell) (s : Side) (hz : u ≤ z)
    (h : ∀ j, u ≤ j → j < v → (OnGamma (lapIter j Parity.blank) ⟨x,s.opposite⟩ ↔ j = z))
    (j : Nat) (hj : u ≤ j) (hjv : j < v) (g : OnGamma (lapIter j Parity.blank) ⟨x,s⟩) :
    ∃ c, c % 2 = j % 2 ∧ (j ≤ z → c + blankVisitTotal u x = countAt u ⟨x,s⟩ + blankVisitTotal j x) ∧
      (z < j → c + 1 + blankVisitTotal u x = countAt u ⟨x,s⟩ + blankVisitTotal j x) := by
  have k1 := countAt_once u v z ⟨x,s.opposite⟩ h hz (j-u) (by omega)
  have k2 := countAt_opposite u x s (j-u)
  rw [Nat.add_sub_cancel' hj] at k1 k2
  exact ⟨countAt j ⟨x,s⟩, countAt_mod_two_on_gamma j _ g, fun l => by have := k1.1 l; omega,
    fun l => by have := k1.2 l; omega⟩

private theorem ind_iff {t : Nat} {q q' : LatticeHalfEdge}
    (h : OnGamma (lapIter t Parity.blank) q ↔ OnGamma (lapIter t Parity.blank) q') : ind t 0 q = ind t 0 q' := by
  by_cases g : OnGamma (lapIter t Parity.blank) q'
  · rw [(ind_one_iff t 0 q').mpr g, (ind_one_iff t 0 q).mpr (h.mpr g)]
  · rw [(ind_zero_iff t 0 q').mpr g, (ind_zero_iff t 0 q).mpr fun k => g (h.mp k)]

/-- **One lap at J.** South is paired with the inward side in the block b and with the outward side in the other block. -/
private theorem J_lap (t : Nat) (b : Rotor) :
    (rotorOf (lapIter t Parity.blank (cellJ18 b)) = b →
      ind t 0 ⟨cellJ18 b,(pairSide b).opposite⟩ = ind t 0 ⟨cellJ18 b,Side.south⟩) ∧
    (rotorOf (lapIter t Parity.blank (cellJ18 b)) = otherBlock b →
      ind t 0 ⟨cellJ18 b,pairSide b⟩ = ind t 0 ⟨cellJ18 b,Side.south⟩) := by
  have k := onGamma_mate (lapIter t Parity.blank) (cellJ18 b) Side.south
  rw [tiling_apply] at k
  constructor <;> intro r <;> rw [r] at k
  · have e : (Tile.ofRotor (oddColour (cellJ18 b)) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide
    rw [e] at k
    exact ind_iff k
  · have e : (Tile.ofRotor (oddColour (cellJ18 b)) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide
    rw [e] at k
    exact ind_iff k

/-! ## The F1 statements -/

/-- **The start of J for w = 4.** J is on the return mask and starts at u in the other block with an even symbol. Its outward
weight is 1, and it has two units in the block b and three in the other block. -/
theorem f1_w_four_j (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4) :
    F1WFourJ18 u v b := by
  obtain ⟨south, inward, o2, inner, outer, total, -, w3⟩ := f1_j_units u v hu hv huv h18 h b p hb hc hz
  obtain ⟨mask, apart⟩ := unequal_weight_parities_mask u v hu hv huv h (cellJ18 b) Side.south (pairSide b).opposite
    (by rw [south, inward, hw]; decide)
  have rot : rotorOf (lapIter u Parity.blank (cellJ18 b)) = otherBlock b := by
    refine (rotor_cases b _).resolve_left fun r => apart ?_
    rw [tiling_apply, r]
    cases b <;> decide
  -- south is paired outward at u, so the outward weight has the parity of the south weight 1
  have odd : o18 u v b % 2 = 1 := by
    apply Classical.byContradiction
    intro k
    refine (unequal_weight_parities_mask u v hu hv huv h (cellJ18 b) Side.south (pairSide b) ?_).2 ?_
    · have e : edgeWeight u v ⟨cellJ18 b,pairSide b⟩ = o18 u v b := rfl
      rw [south, e]
      omega
    · rw [tiling_apply, rot]
      cases b <;> decide
  have tot5 : visitTotal u v (cellJ18 b) = 5 := by omega
  refine ⟨mask, rot, five_even _ _ (h.2.1 (cellJ18 b)) ?_, by omega, tot5, by omega, by omega⟩
  have tot := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (cellJ18 b)
  rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four]
  omega

/-- **The order of the uses of J for w = 4**, for every E with its table and every lap L of the visit to P. -/
theorem f1_w_four_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots)
    (L : Nat) (hL : F1PWitness18 u v b L) :
    ∃ a d n f, F1JOrder18 u v p b E L a d n f := by
  obtain ⟨mask, rot, even, -, total, -⟩ := f1_w_four_j u v hu hv huv h18 h b p hb hc hz hw
  obtain ⟨-, -, -, -, uses, rotL, -⟩ := f1_j_at_L u v hu hv huv h18 h b p hb hc hz E slots hl L hL
  have tot := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (cellJ18 b)
  -- the block of a lap from the units since u
  have block : ∀ j, blankVisitTotal u (cellJ18 b) ≤ blankVisitTotal j (cellJ18 b) →
      (rotorOf (lapIter j Parity.blank (cellJ18 b)) = b ↔
        2 ≤ (blankVisitTotal j (cellJ18 b) - blankVisitTotal u (cellJ18 b)) % 4) := fun j le => by
    have k := block_table b _ (lapIter j Parity.blank (cellJ18 b)) rot even
    rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four] at k
    exact k.trans (by omega)
  have le : ∀ j, u ≤ j → blankVisitTotal u (cellJ18 b) ≤ blankVisitTotal j (cellJ18 b) :=
    fun j hj => blankVisitTotal_mono hj _
  have ns : ∀ j, ind j 0 ⟨cellJ18 b,Side.north⟩ + ind j 0 ⟨cellJ18 b,Side.south⟩ =
      visitCount (lapIter j Parity.blank) (cellJ18 b) := fun j => ind_ns j 0 _
  have evenU : blankVisitTotal u (cellJ18 b) % 2 = 0 := by
    rw [blank_symbol_val_eq_visitTotal_mod_four] at even
    omega
  obtain ⟨a, d, n, f, ua, ad, dL, Lf, dn, nf, fv, Ta, Td, Tf, Tn, tab⟩ := chronology u v L
    (fun j => blankVisitTotal j (cellJ18 b)) (fun j => ind j 0 ⟨cellJ18 b,(pairSide b).opposite⟩)
    (fun j => ind j 0 ⟨cellJ18 b,pairSide b⟩) (fun j => ind j 0 ⟨cellJ18 b,Side.north⟩)
    (fun j => ind j 0 ⟨cellJ18 b,Side.south⟩) (Nat.le_of_lt huv)
    (fun j _ _ => by
      show blankVisitTotal (j+1) _ = blankVisitTotal j _ + (ind j 0 _ + ind j 0 _)
      rw [ns j]
      exact PlateauSixLap.blankVisitTotal_succ j _)
    (fun j _ _ => by
      have k : ind j 0 ⟨cellJ18 b,pairSide b⟩ + ind j 0 ⟨cellJ18 b,(pairSide b).opposite⟩ =
        visitCount (lapIter j Parity.blank) (cellJ18 b) := ind_opp j 0 _ _
      exact (Nat.add_comm _ _).trans (k.trans (ns j).symm))
    (fun j _ _ => ⟨ind_le_one _ _ _, ind_le_one _ _ _, ind_le_one _ _ _⟩)
    (fun j hj _ => by
      have k := block j (le j hj)
      rcases rotor_cases b (rotorOf (lapIter j Parity.blank (cellJ18 b))) with r | r
      · exact Or.inl ⟨k.mp r, (J_lap j b).1 r⟩
      · exact Or.inr ⟨Nat.lt_of_not_le fun g => other_ne b ((k.mpr g).symm.trans r), (J_lap j b).2 r⟩)
    (fun j hj _ two => by
      have k : (lapIter j Parity.blank (cellJ18 b)).val % 2 = 0 :=
        congrArg Fin.val (stageH1 Parity.blank blank_blockAligned j _ ((ns j).symm.trans two))
      rw [blank_symbol_val_eq_visitTotal_mod_four] at k
      have := le j hj
      show (blankVisitTotal j (cellJ18 b) - blankVisitTotal u (cellJ18 b)) % 2 = 0
      omega)
    (fun j hj hjv => ⟨fun e => (ind_one_iff j 0 _).mpr ((uses j hj hjv).1.mpr e),
      fun e => (ind_zero_iff j 0 _).mpr (mt (uses j hj hjv).1.mp e)⟩)
    hL.1 hL.2.1 ((block L (le L hL.1)).mp rotL) (by
      show blankVisitTotal v (cellJ18 b) = blankVisitTotal u (cellJ18 b) + 5
      omega)
  -- the tables in terms of the sides
  have side : ∀ j, u ≤ j → j < v →
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,(pairSide b).opposite⟩ ↔ j = a ∨ j = d ∨ j = L ∨ j = f) ∧
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,Side.north⟩ ↔ j = a ∨ j = d ∨ j = n ∨ j = f) ∧
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ ↔ j = n) := fun j hj hjv =>
    ⟨(ind_one_iff j 0 _).symm.trans (tab j hj hjv).1, (ind_one_iff j 0 _).symm.trans (tab j hj hjv).2.1,
      (ind_one_iff j 0 _).symm.trans (tab j hj hjv).2.2.1⟩
  have evenL := hL.2.2.1
  -- parities of the inward uses, from the single outward use at n
  have outward : ∀ j, u ≤ j → j < v →
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,(pairSide b).opposite.opposite⟩ ↔ j = n) := by
    have e : (pairSide b).opposite.opposite = pairSide b := by cases b <;> rfl
    rw [e]
    exact fun j hj hjv => (side j hj hjv).2.2
  have inw := use_parity u v n (cellJ18 b) (pairSide b).opposite (by omega) outward
  obtain ⟨ca, pa, qa, -⟩ := inw a ua (by omega) ((side a ua (by omega)).1.mpr (Or.inl rfl))
  obtain ⟨cd, pd, qd, -⟩ := inw d (by omega) (by omega) ((side d (by omega) (by omega)).1.mpr (Or.inr (Or.inl rfl)))
  obtain ⟨cL, pL, qL, qL'⟩ := inw L hL.1 hL.2.1 ((side L hL.1 hL.2.1).1.mpr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨cf, pf, -, qf⟩ := inw f (by omega) fv ((side f (by omega) fv).1.mpr (Or.inr (Or.inr (Or.inr rfl))))
  -- parity of the third north use, from the single south use at L
  have nor := use_parity u v L (cellJ18 b) Side.north hL.1 fun j hj hjv => (uses j hj hjv).1
  obtain ⟨ka, ra, sa, -⟩ := nor a ua (by omega) ((side a ua (by omega)).2.1.mpr (Or.inl rfl))
  obtain ⟨kn, rn, sn, sn'⟩ := nor n (by omega) (by omega)
    ((side n (by omega) (by omega)).2.1.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have a0 : a % 2 = 0 := by omega
  have n0 : n % 2 = 0 := by omega
  have late : u + 3 ≤ a := by
    refine Nat.le_of_not_lt fun l => ?_
    have z0 := returnMask_visitCount_zero u v hu hv h _ mask
    have z1 := returnMask_visitCount_one_zero u v hu hv h _ mask
    have z2 := returnMask_visitCount_two_zero u v hu hv h _ mask
    have g := (side a ua (by omega)).1.mpr (Or.inl rfl)
    rcases (show a = u ∨ a = u + 1 ∨ a = u + 2 by omega) with k | k | k <;> rw [k] at g
    · exact (visitCount_zero_iff _ _).mp z0 _ g
    · exact (visitCount_zero_iff _ _).mp z1 _ g
    · exact (visitCount_zero_iff _ _).mp z2 _ g
  refine ⟨a, d, n, f, late, ad, dL, Lf, dn, nf, fv, a0, by omega, evenL, n0, by omega, ?_, fun j hj hjv =>
    ⟨(side j hj hjv).1, (side j hj hjv).2.1, (uses j hj hjv).1, (side j hj hjv).2.2, ?_, fun vis => ?_⟩⟩
  · by_cases ne : n = L
    · exact Or.inl ne
    · have e := ((uses n (by omega) (by omega)).2 ((side n (by omega) (by omega)).2.2.mpr rfl)).resolve_left ne
      refine Or.inr ⟨e, ?_, ne⟩
      rcases hl.1 with ⟨k, -⟩ | ⟨k, -⟩
      · exact k
      · have := ((lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 E (by omega)).2.2
        omega
  · rw [← ns j]
    exact (tab j hj hjv).2.2.2.1
  · rw [← ns j] at vis
    exact (block j (le j hj)).trans ((tab j hj hjv).2.2.2.2 vis)

/-- **The profile for w = 4**, with the same E, `slots` and L in all statements. -/
theorem f1_w_four_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4) :
    ∃ E slots L a d n f, F1LinksAt u p b E slots ∧ F1Exceptional18 u p b E ∧
      F1PWitness18 u v b L ∧ F1JLinks18 u v p b E L ∧ F1JUnits18 u v b ∧
      F1WFourJ18 u v b ∧ F1JOrder18 u v p b E L a d n f := by
  obtain ⟨E, slots, L, hl, hx, hL, links, units⟩ := f1_j_profile u v hu hv huv h18 h b p hb hc hz
  obtain ⟨a, d, n, f, order⟩ := f1_w_four_order u v hu hv huv h18 h b p hb hc hz hw E slots hl L hL
  exact ⟨E, slots, L, a, d, n, f, hl, hx, hL, links, units, f1_w_four_j u v hu hv huv h18 h b p hb hc hz hw, order⟩

end TurmiteLean.Highways.PlateauEighteenLap
