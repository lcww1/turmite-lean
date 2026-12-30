import EvenDilation.Contours

/-!
# Laps, certificates and dilation

Lemma 2 (`even_of_two_passes`, `certificate_after`), Lemma 3 (`frozen_letter`) and the theorem of section 2
(`at_return`, `ant_state`, `dilation`).
-/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-! ## Repeated words -/

theorem getElem?_flatMap_replicate (l : List Rotor) (m : Nat) (hm : 0 < m) (s : Nat) :
    (l.flatMap (List.replicate m))[s]? = l[s/m]? := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    by_cases h : s < m
    · rw [List.getElem?_append_left (by simpa using h), Nat.div_eq_of_lt h]
      simp [h]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt h), List.length_replicate, ih]
      have e : s/m = (s-m)/m + 1 := by
        conv => lhs; rw [show s = (s-m)+m by omega]
        exact Nat.add_div_right _ hm
      rw [e, List.getElem?_cons_succ]

theorem letter_dilate (v : Word) (m : Nat) (hm : 0 < m) (s : Nat) :
    letter (dilate v m hm) s = letter v (s/m) := by
  simp only [letter, dilate, getElem?_flatMap_replicate _ m hm]

theorem length_dilate (v : Word) (m : Nat) (hm : 0 < m) :
    (dilate v m hm).turns.length = m * v.turns.length := by
  simp only [dilate]
  induction v.turns with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

/-! ## Lemma 2 -/

section Lap
variable {v : Word} {σ : Cell → Nat} {l : Position → Nat} {L : Nat}

/-- Labels are constant along the contour through `e₀`. -/
theorem IsCertificate.on_contour (K : IsCertificate v σ l) {p : Position}
    (h : OnContour (letters v σ) p) : l p % 2 = l home % 2 := by
  obtain ⟨j,rfl⟩ := h
  induction j with
  | zero => rfl
  | succ j ih => exact (K.along _ (proper_follow _ j)).trans ih

/-- Lemma 2(a): a cell that the contour enters twice is in an even state. -/
theorem even_of_two_passes (K : IsCertificate v σ l) (x : Cell) (h : passes (letters v σ) x = 2) :
    σ x % 2 = 0 := by
  obtain ⟨s,hs⟩ := exists_proper x
  have two := passes_two (letters v σ) hs
  have h1 := ind_le (OnContour (letters v σ) (x,s))
  have h2 := ind_le (OnContour (letters v σ) (flip (x,s)))
  simp only at two
  have on1 : OnContour (letters v σ) (x,s) := by
    apply Classical.byContradiction
    intro n
    rw [ind_false n] at two
    omega
  have on2 : OnContour (letters v σ) (flip (x,s)) := by
    apply Classical.byContradiction
    intro n
    rw [ind_false n] at two
    omega
  have e := K.cell _ hs
  have e1 := K.on_contour on1
  have e2 := K.on_contour on2
  simp only at e
  omega

/-- If the letter of a cell changes during a lap, its new state is even. -/
theorem even_of_change (K : IsCertificate v σ l) (valid : ∀ x, σ x < 2 * v.turns.length) (x : Cell)
    (h : letters v (after v σ) x ≠ letters v σ x) : after v σ x % 2 = 0 := by
  have bound := passes_le_two (letters v σ) x
  have two := even_of_two_passes K x
  have hx := valid x
  have hdiv : after v σ x / 2 ≠ σ x / 2 := fun e => h (by simp only [letters, e])
  unfold after at hdiv ⊢
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 _)]
  rcases (show passes (letters v σ) x = 0 ∨ passes (letters v σ) x = 1 ∨ passes (letters v σ) x = 2 by omega)
    with c | c | c
  · rw [c, Nat.add_zero, Nat.mod_eq_of_lt hx] at hdiv
    exact absurd rfl hdiv
  · rw [c] at hdiv ⊢
    apply Classical.byContradiction
    intro odd
    rw [Nat.mod_eq_of_lt (by omega)] at hdiv
    omega
  · have := two c
    omega

/-- The other letter sends a side where the first letter sends the other entry side. -/
theorem next_other_letter (r r' : Cell → Rotor) (p : Position) (h : r' p.1 ≠ r p.1) :
    next r' p = next r (flip p) := by
  obtain ⟨x,s⟩ := p
  simp only [next, flip] at h ⊢
  cases e : r x <;> cases e' : r' x <;> simp only [e, e', ne_eq, not_true_eq_false] at h ⊢ <;>
    cases s <;> rfl

/-- Lemma 2(d): adding 1 on the sides of the contour gives a certificate for the new board. -/
theorem certificate_after (K : IsCertificate v σ l) (valid : ∀ x, σ x < 2 * v.turns.length)
    (C : Closed (letters v σ) L) :
    IsCertificate v (after v σ) (fun p => l p + ind (OnContour (letters v σ) p)) := by
  have cell : ∀ p, Proper p → after v σ p.1 % 2 =
      (l p + ind (OnContour (letters v σ) p) + (l (flip p) + ind (OnContour (letters v σ) (flip p)))) % 2 := by
    intro p hp
    have e := K.cell p hp
    have t := passes_two (letters v σ) hp
    unfold after
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 _), t]
    omega
  refine ⟨?_, cell⟩
  intro p hp
  have same : ∀ q, Proper q →
      (l (next (letters v σ) q) + ind (OnContour (letters v σ) (next (letters v σ) q))) % 2 =
        (l q + ind (OnContour (letters v σ) q)) % 2 := by
    intro q hq
    have e := K.along q hq
    rw [ind_congr C.on_next]
    omega
  by_cases h : letters v (after v σ) p.1 = letters v σ p.1
  · have e : next (letters v (after v σ)) p = next (letters v σ) p := by simp only [next, h]
    rw [e]
    exact same p hp
  · rw [next_other_letter _ _ p h, same _ (proper_flip hp)]
    have e := cell p hp
    have ev := even_of_change K valid p.1 h
    omega

theorem finite_after (hσ : FinitelyChanged σ) (C : Closed (letters v σ) L) :
    FinitelyChanged (after v σ) := by
  obtain ⟨S,a,h⟩ := hσ
  refine ⟨S ++ (List.range L).map (fun i => (follow (letters v σ) home i).1), a % (2*v.turns.length), ?_⟩
  intro x hx
  rw [List.mem_append, not_or] at hx
  have none : passes (letters v σ) x = 0 := by
    rw [← C.visits_full]
    have key : ∀ s, ind (Seen (letters v σ) L (x,s)) = 0 := by
      intro s
      apply ind_false
      rintro ⟨i,hi,e⟩
      exact hx.2 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, congrArg Prod.fst e⟩)
    simp only [visits, key]
  simp only [after, none, Nat.add_zero, h x hx.1]

end Lap

theorem Admissible.closes {v : Word} {σ : Cell → Nat} (A : Admissible v σ) :
    ∃ n, 0 < n ∧ follow (letters v σ) home n = home := by
  obtain ⟨S,a,h⟩ := A.finite
  exact contour_closes _ S (letter v (a/2)) (fun x hx => by simp only [letters, h x hx]) home

theorem Admissible.closed {v : Word} {σ : Cell → Nat} (A : Admissible v σ) :
    Closed (letters v σ) (period (letters v σ)) :=
  ⟨(period_spec A.closes).1, (period_spec A.closes).2.1, (period_spec A.closes).2.2⟩

theorem Admissible.after {v : Word} {σ : Cell → Nat} (A : Admissible v σ) : Admissible v (after v σ) where
  valid x := Nat.mod_lt _ (Nat.mul_pos (by omega) (List.length_pos_iff.mpr v.nonempty))
  finite := finite_after A.finite A.closed
  certified := by
    obtain ⟨l,K⟩ := A.certified
    exact ⟨_, certificate_after K A.valid A.closed⟩

theorem Admissible.board {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (i : Nat) :
    Admissible v (board v σ i) := by
  induction i with
  | zero => exact A
  | succ i ih => exact ih.after

/-! ## Lemma 3 -/

/-- Lemma 3: while a cell has taken fewer than `k c` steps from the state `k s`, or none, it shows the letter of
`s`. The state number does not reach the length of the word. -/
theorem frozen_letter (k s c p n : Nat) (hk : 0 < k) (hs : s < 2*n) (hc : c ≤ 2) (even : c = 2 → s % 2 = 0)
    (hp : p < k*c ∨ p = 0) : k*s + p < 2*k*n ∧ (k*s + p) / (2*k) = s/2 := by
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < 2 ∧ s = 2*a+b := ⟨s/2, s%2, Nat.mod_lt _ (by omega), by omega⟩
  have small : k*b + p < 2*k := by
    have one : k*b ≤ k*1 := Nat.mul_le_mul_left k (by omega)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · omega
    · omega
    · have : b = 0 := by have := even rfl; omega
      subst this
      omega
  have e : k*(2*a+b) + p = 2*k*a + (k*b+p) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 2]
    omega
  constructor
  · have : 2*k*(a+1) ≤ 2*k*n := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    omega
  · rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt small]
    omega

/-! ## k rounds of one contour -/

theorem run_add (w : Word) (s : State) (a b : Nat) : run w s (a+b) = run w (run w s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (step w) ih

/-- One step of the ant inside round `m`. By Lemma 3 it reads the letter it saw at the start. -/
theorem round_step {v : Word} {σ : Cell → Nat} {l : Position → Nat}
    (valid : ∀ x, σ x < 2 * v.turns.length)
    (C : Closed (letters v σ) (period (letters v σ))) (K : IsCertificate v σ l) (k : Nat) (hk : 0 < k)
    (m : Nat) (hm : m < k) (q : Nat) (hq : q+1 ≤ period (letters v σ))
    (before : run (dilate v (2*k) (by omega)) (start fun x => k * σ x) (m * period (letters v σ) + q) =
      ⟨(follow (letters v σ) home q).1, (follow (letters v σ) home q).2,
        fun x => (k * σ x + m * passes (letters v σ) x + visits (letters v σ) q x) %
          (2*k*v.turns.length)⟩) :
    run (dilate v (2*k) (by omega)) (start fun x => k * σ x) (m * period (letters v σ) + (q+1)) =
      ⟨(follow (letters v σ) home (q+1)).1, (follow (letters v σ) home (q+1)).2,
        fun x => (k * σ x + m * passes (letters v σ) x + visits (letters v σ) (q+1) x) %
          (2*k*v.turns.length)⟩ := by
  have used : visits (letters v σ) q (follow (letters v σ) home q).1 + 1 ≤
      passes (letters v σ) (follow (letters v σ) home q).1 := by
    have a := C.visits_succ (show q < period (letters v σ) by omega) (follow (letters v σ) home q).1
    rw [ite_eq_left rfl] at a
    rw [← a, ← C.visits_full]
    exact visits_mono _ hq _
  have count : m * passes (letters v σ) (follow (letters v σ) home q).1 +
      visits (letters v σ) q (follow (letters v σ) home q).1 <
        k * passes (letters v σ) (follow (letters v σ) home q).1 := by
    have := Nat.mul_le_mul_right (passes (letters v σ) (follow (letters v σ) home q).1) (show m+1 ≤ k from hm)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨small,quot⟩ := frozen_letter k _ _ _ _ hk (valid (follow (letters v σ) home q).1)
    (passes_le_two _ _) (even_of_two_passes K _) (Or.inl count)
  rw [← Nat.add_assoc] at small quot
  have read : letter (dilate v (2*k) (by omega))
      ((k * σ (follow (letters v σ) home q).1 + m * passes (letters v σ) (follow (letters v σ) home q).1 +
        visits (letters v σ) q (follow (letters v σ) home q).1) % (2*k*v.turns.length)) =
      letters v σ (follow (letters v σ) home q).1 := by
    rw [Nat.mod_eq_of_lt small, letter_dilate, quot]
    rfl
  rw [← Nat.add_assoc]
  change step _ (run _ _ _) = _
  rw [before]
  unfold letter at read
  simp only [step, State.read, read, length_dilate, State.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext x
  rw [C.visits_succ (show q < period (letters v σ) by omega) x]
  by_cases hx : x = (follow (letters v σ) home q).1
  · subst hx
    simp only [ite_true, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [hx, ite_false, Nat.add_zero]

/-- The state of `X_k` after `m` complete rounds and `q` further steps of the contour. Only a certificate and
a closed contour are needed here, not (H1). For `k = 1` and `m = 0` this is Lemma 2(b) and (c). -/
theorem rounds {v : Word} {σ : Cell → Nat} {l : Position → Nat} (valid : ∀ x, σ x < 2 * v.turns.length)
    (K : IsCertificate v σ l) (C : Closed (letters v σ) (period (letters v σ))) (k : Nat) (hk : 0 < k) (m : Nat) (hm : m < k)
    (q : Nat) (hq : q ≤ period (letters v σ)) :
    run (dilate v (2*k) (by omega)) (start fun x => k * σ x) (m * period (letters v σ) + q) =
      ⟨(follow (letters v σ) home q).1, (follow (letters v σ) home q).2,
        fun x => (k * σ x + m * passes (letters v σ) x + visits (letters v σ) q x) %
          (2*k*v.turns.length)⟩ := by
  induction m generalizing q with
  | zero =>
    induction q with
    | zero =>
      have small : ∀ x, k * σ x < 2*k*v.turns.length := by
        intro x
        have := Nat.mul_lt_mul_of_pos_left (valid x) hk
        rwa [← Nat.mul_assoc, Nat.mul_comm k 2] at this
      simp only [Nat.zero_mul, Nat.add_zero, run, start, follow, home, visits_zero, Nat.mod_eq_of_lt (small _)]
    | succ q ih => exact round_step valid C K k hk 0 hm q hq (ih (by omega))
  | succ m ihm =>
    induction q with
    | zero =>
      have before := ihm (by omega) (period (letters v σ)) (Nat.le_refl _)
      rw [show (m+1) * period (letters v σ) + 0 = m * period (letters v σ) + period (letters v σ) by
        rw [Nat.succ_mul, Nat.add_zero], before, C.back]
      simp only [follow, visits_zero, C.visits_full, Nat.add_zero, Nat.succ_mul, Nat.add_assoc]
    | succ q ih => exact round_step valid C K k hk (m+1) hm q hq (ih (by omega))

/-! ## The theorem -/

section Main
variable {v : Word} {σ : Cell → Nat} (A : Admissible v σ)
include A

theorem lapLength_pos (i : Nat) : 0 < lapLength v σ i := (A.board i).closed.positive

omit A in
theorem start_scaled_after {τ : Cell → Nat} (B : Admissible v τ) (k : Nat) (hk : 0 < k) :
    run (dilate v (2*k) (by omega)) (start fun x => k * τ x) (k * period (letters v τ)) =
      start fun x => k * after v τ x := by
  obtain ⟨l,K⟩ := B.certified
  have last := rounds B.valid K B.closed k hk (k-1) (by omega) _ (Nat.le_refl _)
  have e : (k-1) * period (letters v τ) + period (letters v τ) = k * period (letters v τ) := by
    rw [← Nat.succ_mul]; congr 1; omega
  rw [e, B.closed.back] at last
  rw [last]
  simp only [start, home, State.mk.injEq, true_and]
  funext x
  have e2 : k * τ x + (k-1) * passes (letters v τ) x + visits (letters v τ) (period (letters v τ)) x =
      k * (τ x + passes (letters v τ) x) := by
    rw [B.closed.visits_full, Nat.add_assoc, ← Nat.succ_mul, Nat.mul_add]
    congr 2
    omega
  rw [e2]
  unfold after
  rw [← Nat.mul_mod_mul_left, ← Nat.mul_assoc, Nat.mul_comm k 2]

/-- At time `k T_i` the ant `X_k` is at `e₀` with board `k σ_i`. -/
theorem at_return (k : Nat) (hk : 0 < k) (i : Nat) :
    ant v σ k hk (k * returnTime v σ i) = start fun x => k * board v σ i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold ant at ih ⊢
    rw [returnTime, Nat.mul_add, run_add, ih]
    exact start_scaled_after (A.board i) k hk

/-- The whole state of `X_k` at time `k T_i + m L_i + q`. -/
theorem ant_state (k : Nat) (hk : 0 < k) (i m q : Nat) (hm : m < k) (hq : q ≤ lapLength v σ i) :
    ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i + q) =
      ⟨(follow (letters v (board v σ i)) home q).1, (follow (letters v (board v σ i)) home q).2,
        fun x => (k * board v σ i x + m * passes (letters v (board v σ i)) x +
          visits (letters v (board v σ i)) q x) % (2*k*v.turns.length)⟩ := by
  have h := at_return A k hk i
  unfold ant at h ⊢
  rw [Nat.add_assoc, run_add, h]
  obtain ⟨l,K⟩ := (A.board i).certified
  exact rounds (A.board i).valid K (A.board i).closed k hk m hm q hq

theorem ant_pose (k : Nat) (hk : 0 < k) (i m q : Nat) (hm : m < k) (hq : q ≤ lapLength v σ i) :
    pose (ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i + q)) =
      follow (letters v (board v σ i)) home q := by
  rw [ant_state A k hk i m q hm hq]
  rfl

/-- The base ant is `X_1`, and `σ_i` is its board at time `T_i`. -/
theorem base_at_return (i : Nat) :
    ant v σ 1 (by omega) (returnTime v σ i) = start (board v σ i) := by
  have := at_return A 1 (by omega) i
  simpa only [Nat.one_mul] using this

theorem base_pose (i q : Nat) (hq : q ≤ lapLength v σ i) :
    pose (ant v σ 1 (by omega) (returnTime v σ i + q)) = follow (letters v (board v σ i)) home q := by
  have := ant_pose A 1 (by omega) i 0 q (by omega) hq
  simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using this

/-- Part 1 (laps): the base ant goes once round `Γ_i`, starting and ending at `e₀` and not meeting it between. -/
theorem laps (i : Nat) :
    0 < lapLength v σ i ∧ returnTime v σ (i+1) = returnTime v σ i + lapLength v σ i ∧
    (∀ q, q ≤ lapLength v σ i → pose (ant v σ 1 (by omega) (returnTime v σ i + q)) =
      follow (letters v (ant v σ 1 (by omega) (returnTime v σ i)).symbols) home q) ∧
    (∀ q, q ≤ lapLength v σ i →
      (pose (ant v σ 1 (by omega) (returnTime v σ i + q)) = home ↔ q = 0 ∨ q = lapLength v σ i)) ∧
    (∀ x, (ant v σ 1 (by omega) (returnTime v σ (i+1))).symbols x =
      ((ant v σ 1 (by omega) (returnTime v σ i)).symbols x +
        passes (letters v (ant v σ 1 (by omega) (returnTime v σ i)).symbols) x) % (2 * v.turns.length)) := by
  have C := (A.board i).closed
  refine ⟨C.positive, rfl, ?_, ?_, ?_⟩
  · intro q hq
    rw [base_pose A i q hq, base_at_return A i]
    rfl
  · intro q hq
    rw [base_pose A i q hq]
    constructor
    · intro h
      by_cases h0 : q = 0
      · exact Or.inl h0
      · by_cases hL : q = lapLength v σ i
        · exact Or.inr hL
        · exact absurd h (C.least q (by omega) (by unfold lapLength at hq hL; omega))
    · rintro (rfl | rfl)
      · rfl
      · exact C.back
  · intro x
    rw [base_at_return A i, base_at_return A (i+1)]
    rfl

/-- Part 2 (dilation): in each of its `k` rounds, `X_k` repeats the lap of the base ant side by side. -/
theorem dilation (k : Nat) (hk : 0 < k) (i m q : Nat) (hm : m < k) (hq : q ≤ lapLength v σ i) :
    pose (ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i + q)) =
      pose (ant v σ 1 (by omega) (returnTime v σ i + q)) := by
  rw [ant_pose A k hk i m q hm hq, base_pose A i q hq]

/-- Part 3 (states): the board of `X_k` after `m` rounds, for `0 ≤ m ≤ k`. -/
theorem states (k : Nat) (hk : 0 < k) (i m : Nat) (hm : m ≤ k) (x : Cell) :
    (ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i)).symbols x =
      (k * (ant v σ 1 (by omega) (returnTime v σ i)).symbols x +
        m * passes (letters v (ant v σ 1 (by omega) (returnTime v σ i)).symbols) x) %
          (2*k*v.turns.length) := by
  rw [base_at_return A i]
  simp only [start]
  by_cases h : m < k
  · have := ant_state A k hk i m 0 h (Nat.zero_le _)
    rw [Nat.add_zero] at this
    rw [this]
    simp only [visits_zero, Nat.add_zero]
  · have e : m = k := by omega
    subst e
    have := at_return A m hk (i+1)
    rw [returnTime, Nat.mul_add] at this
    rw [this]
    simp only [start, board, after]
    rw [← Nat.mul_mod_mul_left, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_add]

/-- Part 3 at `m = 0`: exactly `k` times the state of the base ant, with no reduction. -/
theorem states_at_return (k : Nat) (hk : 0 < k) (i : Nat) (x : Cell) :
    (ant v σ k hk (k * returnTime v σ i)).symbols x = k * (ant v σ 1 (by omega) (returnTime v σ i)).symbols x := by
  rw [at_return A k hk i, base_at_return A i]
  rfl

end Main

end TurmiteLean.EvenDilation
