import EvenDilation.Dilation

/-! # Starts that satisfy the hypotheses, and Corollaries 1 to 8 -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-! ## Section 4: starts -/

/-- On an even board the label 0 is a certificate. -/
theorem even_certificate {v : Word} {σ : Cell → Nat} (even : ∀ x, σ x % 2 = 0) :
    IsCertificate v σ (fun _ => 0) := ⟨fun _ _ => rfl, fun p _ => by simp [even p.1]⟩

/-- Corollary 1: even states, constant outside a finite set. -/
theorem even_start (v : Word) (σ : Cell → Nat) (valid : ∀ x, σ x < 2 * v.turns.length)
    (finite : FinitelyChanged σ) (even : ∀ x, σ x % 2 = 0) : Admissible v σ :=
  ⟨valid, finite, _, even_certificate even⟩

/-- Corollary 2: changing even cells by even amounts keeps a certificate. -/
theorem even_changes {v : Word} {σ τ : Cell → Nat} {l : Position → Nat} (K : IsCertificate v σ l)
    (h : ∀ x, τ x ≠ σ x → σ x % 2 = 0 ∧ τ x % 2 = 0) : IsCertificate v τ l := by
  constructor
  · intro p hp
    by_cases e : letters v τ p.1 = letters v σ p.1
    · have : next (letters v τ) p = next (letters v σ) p := by simp only [next, e]
      rw [this]
      exact K.along p hp
    · have ne : τ p.1 ≠ σ p.1 := fun hh => e (by simp only [letters, hh])
      rw [next_other_letter _ _ p e, K.along _ (proper_flip hp)]
      have a := K.cell p hp
      have b := (h p.1 ne).1
      omega
  · intro p hp
    have a := K.cell p hp
    by_cases e : τ p.1 = σ p.1
    · rw [e]; exact a
    · have b := h p.1 e
      omega

/-- Corollary 2 with (H1) kept: finitely many such changes leave the start admissible. -/
theorem even_changes_admissible {v : Word} {σ τ : Cell → Nat} (A : Admissible v σ)
    (valid : ∀ x, τ x < 2 * v.turns.length) (S : List Cell) (outside : ∀ x, x ∉ S → τ x = σ x)
    (h : ∀ x, τ x ≠ σ x → σ x % 2 = 0 ∧ τ x % 2 = 0) : Admissible v τ := by
  obtain ⟨S',a,hS'⟩ := A.finite
  obtain ⟨l,K⟩ := A.certified
  refine ⟨valid, ⟨S ++ S', a, fun x hx => ?_⟩, l, even_changes K h⟩
  rw [List.mem_append, not_or] at hx
  rw [outside x hx.1, hS' x hx.2]

/-- For the uniform letter `a` and corner (i+½, j+½), use (i+1) mod 2.
    This is the complement of the paper's bit. Flipping all bits preserves C1 and C2. -/
def cornerLabel (a : Rotor) (p : Position) : Nat :=
  ((match a, p.2 with
    | .left, .north => p.1.1 | .left, .south => p.1.1 + 1
    | .right, .north => p.1.1 + 1 | .right, .south => p.1.1
    | _, .east => p.1.1 | _, .west => p.1.1 + 1) % 2).toNat

/-- The start label of the constant board `a`: 0 if `a` is even, and otherwise the corner label. -/
def uniformLabel (v : Word) (a : Nat) : Position → Nat :=
  if a % 2 = 0 then fun _ => 0 else cornerLabel (letter v (a/2))

theorem uniform_certificate (v : Word) (a : Nat) : IsCertificate v (fun _ => a) (uniformLabel v a) := by
  unfold uniformLabel
  by_cases even : a % 2 = 0
  · rw [ite_eq_left even]
    exact even_certificate fun _ => even
  · rw [ite_eq_right even]
    constructor
    · rintro ⟨⟨x,y⟩,s⟩ hp
      simp only [next, letters]
      cases letter v (a/2) <;> cases s <;>
        simp [cornerLabel, Parity.turn, Parity.turnLeft, Parity.turnRight, neighbour, Proper] at hp ⊢ <;> omega
    · rintro ⟨⟨x,y⟩,s⟩ hp
      cases letter v (a/2) <;> cases s <;>
        simp [cornerLabel, flip, Side.opposite] <;> omega

/-- Corollary 3, first statement: every constant board has a certificate. -/
theorem uniform_start (v : Word) (a : Nat) (ha : a < 2 * v.turns.length) : Admissible v (fun _ => a) :=
  ⟨fun _ => ha, ⟨[], a, fun _ _ => rfl⟩, _, uniform_certificate v a⟩

/-! ## Every time belongs to one step of one round -/

section Times
variable {v : Word} {σ : Cell → Nat} (A : Admissible v σ)
include A

theorem returnTime_ge (i : Nat) : i ≤ returnTime v σ i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := lapLength_pos A i
    rw [returnTime]
    omega

omit A in
theorem returnTime_mono {i j : Nat} (h : i ≤ j) : returnTime v σ i ≤ returnTime v σ j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem exists_round (k : Nat) (hk : 0 < k) (t : Nat) :
    ∃ i m q, m < k ∧ q < lapLength v σ i ∧ t = k * returnTime v σ i + m * lapLength v σ i + q := by
  induction t with
  | zero => exact ⟨0, 0, 0, hk, lapLength_pos A 0, by simp [returnTime]⟩
  | succ t ih =>
    obtain ⟨i,m,q,hm,hq,rfl⟩ := ih
    by_cases h : q+1 < lapLength v σ i
    · exact ⟨i, m, q+1, hm, h, rfl⟩
    · by_cases h' : m+1 < k
      · refine ⟨i, m+1, 0, h', lapLength_pos A i, ?_⟩
        rw [Nat.succ_mul]
        omega
      · refine ⟨i+1, 0, 0, hk, lapLength_pos A (i+1), ?_⟩
        have e : k = m+1 := by omega
        subst e
        rw [returnTime, Nat.mul_add, Nat.succ_mul m (lapLength v σ i)]
        omega

omit A in
theorem round_lt (k : Nat) {i m q : Nat} (hm : m < k) (hq : q < lapLength v σ i) :
    k * returnTime v σ i + m * lapLength v σ i + q < k * returnTime v σ (i+1) := by
  have := Nat.mul_le_mul_right (lapLength v σ i) (show m+1 ≤ k from hm)
  rw [Nat.succ_mul] at this
  rw [returnTime, Nat.mul_add]
  omega

omit A in
/-- The decomposition of a time is unique. -/
theorem round_unique (k : Nat) {i m q i' m' q' : Nat} (hm : m < k) (hq : q < lapLength v σ i)
    (hm' : m' < k) (hq' : q' < lapLength v σ i')
    (e : k * returnTime v σ i + m * lapLength v σ i + q =
      k * returnTime v σ i' + m' * lapLength v σ i' + q') : i = i' ∧ m = m' ∧ q = q' := by
  have key : ∀ {a b c a' b' c' : Nat}, b < k → c < lapLength v σ a → a < a' →
      k * returnTime v σ a + b * lapLength v σ a + c < k * returnTime v σ a' + b' * lapLength v σ a' + c' := by
    intro a b c a' b' c' hb hc h
    have h1 := round_lt (v := v) (σ := σ) k hb hc
    have h2 := Nat.mul_le_mul_left k (returnTime_mono (v := v) (σ := σ) (show a+1 ≤ a' from h))
    omega
  have hi : i = i' := by
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := key (b' := m') (c' := q') hm hq lt
      omega
    · have := key (b' := m) (c' := q) hm' hq' lt
      omega
  subst hi
  have key2 : ∀ {b c b' c' : Nat}, c < lapLength v σ i → b < b' →
      b * lapLength v σ i + c < b' * lapLength v σ i + c' := by
    intro b c b' c' hc h
    have := Nat.mul_le_mul_right (lapLength v σ i) (show b+1 ≤ b' from h)
    rw [Nat.succ_mul] at this
    omega
  have hmm : m = m' := by
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := key2 (c' := q') hq lt
      omega
    · have := key2 (c' := q) hq' lt
      omega
  subst hmm
  exact ⟨rfl, rfl, by omega⟩

/-! ## Corollary 4: returns -/

theorem home_iff (k : Nat) (hk : 0 < k) (t : Nat) :
    pose (ant v σ k hk t) = home ↔ ∃ i m, m < k ∧ t = k * returnTime v σ i + m * lapLength v σ i := by
  constructor
  · intro h
    obtain ⟨i,m,q,hm,hq,rfl⟩ := exists_round A k hk t
    rw [dilation A k hk i m q hm (Nat.le_of_lt hq)] at h
    rcases ((laps A i).2.2.2.1 q (Nat.le_of_lt hq)).mp h with rfl | rfl
    · exact ⟨i, m, hm, rfl⟩
    · omega
  · rintro ⟨i,m,hm,rfl⟩
    exact ant_pose A k hk i m 0 hm (Nat.zero_le _)

theorem returns_forever (k : Nat) (hk : 0 < k) (n : Nat) : ∃ t, n ≤ t ∧ pose (ant v σ k hk t) = home := by
  refine ⟨k * returnTime v σ n, ?_, (home_iff A k hk _).mpr ⟨n, 0, hk, by simp⟩⟩
  exact Nat.le_trans (returnTime_ge A n) (Nat.le_mul_of_pos_left _ hk)

end Times

/-- From some time on, the path repeats with period `p`, shifted by a nonzero vector `d` each time. -/
def Highway (cell : Nat → Cell) : Prop :=
  ∃ (s p : Nat) (d : Cell), 0 < p ∧ d ≠ (0,0) ∧
    ∀ t, s ≤ t → cell (t+p) = ((cell t).1 + d.1, (cell t).2 + d.2)

/-- A path that is at one cell at arbitrarily late times is not a highway. -/
theorem no_highway_of_recurrent (cell : Nat → Cell) (z : Cell) (h : ∀ n, ∃ t, n ≤ t ∧ cell t = z) :
    ¬ Highway cell := by
  rintro ⟨s,p,⟨d1,d2⟩,hp,hd,drift⟩
  have many : ∀ a t, s ≤ t → cell (t + p*a) = ((cell t).1 + a*d1, (cell t).2 + a*d2) := by
    intro a t ht
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, drift _ (by omega), ih]
      apply Prod.ext <;> simp [Int.add_mul, Int.add_assoc]
  -- among p+1 late visits to z, two have the same phase
  have late : ∀ j, ∃ f : Nat → Nat, (∀ i, i < j → s ≤ f i ∧ cell (f i) = z) ∧
      ∀ i i', i < i' → i' < j → f i < f i' := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 0, by omega, by omega⟩
    | succ j ih =>
      obtain ⟨f,hf,mono⟩ := ih
      obtain ⟨B,hB⟩ : ∃ B, ∀ i, i < j → f i < B := by
        clear hf mono
        induction j with
        | zero => exact ⟨0, by omega⟩
        | succ j ih =>
          obtain ⟨B,hB⟩ := ih
          refine ⟨B + f j + 1, fun i hi => ?_⟩
          by_cases e : i = j
          · subst e; omega
          · have := hB i (by omega); omega
      obtain ⟨t,ht,hz⟩ := h (s+B)
      refine ⟨fun i => if i < j then f i else t, ?_, ?_⟩
      · intro i hi
        by_cases e : i < j
        · simpa only [e, ite_true] using hf i e
        · simp only [e, ite_false]
          exact ⟨by omega, hz⟩
      · intro i i' hii hi'
        have hi : i < j := by omega
        by_cases e : i' < j
        · simpa only [hi, e, ite_true] using mono i i' hii e
        · have := hB i hi
          simp only [hi, e, ite_true, ite_false]
          omega
  obtain ⟨f,hf,mono⟩ := late (p+1)
  have phase : ∃ i i', i < i' ∧ i' < p+1 ∧ f i % p = f i' % p := by
    apply Classical.byContradiction
    intro none
    have inj : ∀ i i', i < p+1 → i' < p+1 → f i % p = f i' % p → i = i' := by
      intro i i' hi hi' e
      apply Classical.byContradiction
      intro ne
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · exact none ⟨i,i',lt,hi',e⟩
      · exact none ⟨i',i,lt,hi,e.symm⟩
    have nd : ((List.range (p+1)).map (fun i => f i % p)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro i i' hi hi' ne e
      exact ne (inj i i' (List.mem_range.mp hi) (List.mem_range.mp hi') e)
    have bound := nd.length_le_of_subset (l₂ := List.range p) (by
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      exact List.mem_range.mpr (Nat.mod_lt _ hp))
    simp only [List.length_map, List.length_range] at bound
    omega
  obtain ⟨i,i',lt,hi',e⟩ := phase
  have h1 := hf i (by omega)
  have h2 := hf i' hi'
  have less := mono i i' lt hi'
  have split : f i' = f i + p * ((f i' - f i)/p) := by
    have z0 : (f i' - f i) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq e.symm
    have := Nat.div_add_mod (f i' - f i) p
    omega
  have pos : 0 < (f i' - f i)/p := by
    apply Nat.pos_of_ne_zero
    intro z0
    rw [z0] at split
    omega
  have moved := many ((f i' - f i)/p) (f i) h1.1
  rw [← split, h2.2, h1.2] at moved
  have m1 := congrArg Prod.fst moved
  have m2 := congrArg Prod.snd moved
  simp only at m1 m2
  apply hd
  have a1 : (((f i' - f i)/p : Nat) : Int) * d1 = 0 := by omega
  have a2 : (((f i' - f i)/p : Nat) : Int) * d2 = 0 := by omega
  have nz : (((f i' - f i)/p : Nat) : Int) ≠ 0 := by omega
  exact Prod.ext ((Int.mul_eq_zero.mp a1).resolve_left nz) ((Int.mul_eq_zero.mp a2).resolve_left nz)

section More
variable {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (k : Nat) (hk : 0 < k)
include A

theorem no_highway : ¬ Highway fun t => (ant v σ k hk t).cell :=
  no_highway_of_recurrent _ (0,0) fun n => by
    obtain ⟨t,ht,h⟩ := returns_forever A k hk n
    exact ⟨t, ht, congrArg Prod.fst h⟩

/-! ## Corollary 5: footprints -/

omit A in
/-- `x ∈ V(t)`: the cell `x` has been occupied at one of the times `0, …, t`. -/
def Visited (path : Nat → State) (t : Nat) (x : Cell) : Prop := ∃ u, u ≤ t ∧ (path u).cell = x

theorem footprint (i q : Nat) (hq : q ≤ k * lapLength v σ i) (x : Cell) :
    Visited (ant v σ k hk) (k * returnTime v σ i + q) x ↔
      Visited (ant v σ 1 (by omega)) (returnTime v σ i + min q (lapLength v σ i)) x := by
  have next_time : k * returnTime v σ (i+1) = k * returnTime v σ i + k * lapLength v σ i := by
    rw [returnTime, Nat.mul_add]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,m,r,hm,hr,rfl⟩ := exists_round A k hk u
    refine ⟨returnTime v σ j + r, ?_, (congrArg Prod.fst (dilation A k hk j m r hm (Nat.le_of_lt hr))).symm⟩
    rcases Nat.lt_trichotomy j i with h | h | h
    · have := returnTime_mono (v := v) (σ := σ) (show j+1 ≤ i from h)
      rw [returnTime] at this
      omega
    · subst h
      omega
    · have mono := returnTime_mono (v := v) (σ := σ) (show i+1 ≤ j from h)
      have := Nat.mul_le_mul_left k mono
      have big := Nat.le_mul_of_pos_left (lapLength v σ i) hk
      have r0 : r = 0 := by omega
      have eq : k * returnTime v σ j = k * returnTime v σ (i+1) := by omega
      have eq' := Nat.eq_of_mul_eq_mul_left hk eq
      rw [returnTime] at eq'
      omega
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,m,r,hm,hr,rfl⟩ := exists_round A 1 (by omega) u
    have m0 : m = 0 := by omega
    subst m0
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hu ⊢
    by_cases h : i < j
    · have mono := returnTime_mono (v := v) (σ := σ) (show i+1 ≤ j from h)
      rw [returnTime] at mono
      have r0 : r = 0 := by omega
      subst r0
      refine ⟨0, Nat.zero_le _, ?_⟩
      have a := base_pose A j 0 (Nat.zero_le _)
      exact (congrArg Prod.fst a).symm
    · refine ⟨k * returnTime v σ j + 0 * lapLength v σ j + r, ?_,
        congrArg Prod.fst (dilation A k hk j 0 r hk (Nat.le_of_lt hr))⟩
      by_cases e : j = i
      · subst e
        omega
      · have mono := Nat.mul_le_mul_left k (returnTime_mono (v := v) (σ := σ) (show j+1 ≤ i by omega))
        have := round_lt (v := v) (σ := σ) k hk hr
        omega

/-- `V₁(⌊t/k⌋) ⊆ V_k(t) ⊆ V₁(t)`. -/
theorem footprint_sandwich (t : Nat) (x : Cell) :
    (Visited (ant v σ 1 (by omega)) (t/k) x → Visited (ant v σ k hk) t x) ∧
    (Visited (ant v σ k hk) t x → Visited (ant v σ 1 (by omega)) t x) := by
  obtain ⟨i,m,q,hm,hq,rfl⟩ := exists_round A k hk t
  have inside : m * lapLength v σ i + q < k * lapLength v σ i := by
    have := Nat.mul_le_mul_right (lapLength v σ i) (show m+1 ≤ k from hm)
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.add_assoc]
  have f := footprint A k hk i (m * lapLength v σ i + q) (Nat.le_of_lt inside) x
  have quot : (k * returnTime v σ i + (m * lapLength v σ i + q)) / k =
      returnTime v σ i + (m * lapLength v σ i + q) / k := Nat.mul_add_div hk _ _
  have q1 : (m * lapLength v σ i + q) / k < lapLength v σ i := Nat.div_lt_of_lt_mul inside
  have q2 := Nat.div_le_self (m * lapLength v σ i + q) k
  have big := Nat.le_mul_of_pos_left (returnTime v σ i) hk
  constructor
  · rintro ⟨u,hu,e⟩
    rw [quot] at hu
    exact f.mpr ⟨u, by omega, e⟩
  · intro h
    obtain ⟨u,hu,e⟩ := f.mp h
    exact ⟨u, by omega, e⟩

/-- Any two of the ants `X_k` and `X_j` have comparable footprints, so bounds on area or radius that allow a
constant factor in time pass from one to the other. -/
theorem footprint_transfer (j : Nat) (hj : 0 < j) (t : Nat) (x : Cell)
    (h : Visited (ant v σ k hk) t x) : Visited (ant v σ j hj) (j*t) x := by
  apply (footprint_sandwich A j hj (j*t) x).1
  rw [Nat.mul_div_cancel_left t hj]
  exact (footprint_sandwich A k hk t x).2 h

end More

/-- Through time `t ≥ 1` the distance from the start is at most a constant times `1 + log₂ t`. -/
def LogBounded (path : Nat → State) : Prop :=
  ∃ C : Nat, ∀ t x, 0 < t → Visited path t x → x.1.natAbs ≤ C * (Nat.log2 t + 1) ∧ x.2.natAbs ≤ C * (Nat.log2 t + 1)

theorem log2_mul_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) : Nat.log2 (a*b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  have h1 := Nat.lt_log2_self (n := a)
  have h2 := Nat.lt_log2_self (n := b)
  have h3 := Nat.mul_lt_mul'' h1 h2
  rw [← Nat.pow_add] at h3
  have h4 := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp (Nat.mul_pos ha hb))).mpr h3
  omega

/-- Logarithmic spread for one `k` gives it for every `j`. -/
theorem logBounded_transfer {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (k : Nat) (hk : 0 < k)
    (j : Nat) (hj : 0 < j) (h : LogBounded (ant v σ k hk)) : LogBounded (ant v σ j hj) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C * (Nat.log2 k + 2), fun t x ht hx => ?_⟩
  have b := hC (k*t) x (Nat.mul_pos hk ht) (footprint_transfer A j hj k hk t x hx)
  have le : C * (Nat.log2 (k*t) + 1) ≤ C * (Nat.log2 k + 2) * (Nat.log2 t + 1) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := log2_mul_le hk ht
    have e : (Nat.log2 k + 2) * (Nat.log2 t + 1) =
        Nat.log2 k * Nat.log2 t + Nat.log2 k + 2 * Nat.log2 t + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  exact ⟨Nat.le_trans b.1 le, Nat.le_trans b.2 le⟩

/-! ## Corollary 6: shares of time -/

/-- How many of the times `0, …, t−1` the path spends at positions with the property `P`. -/
noncomputable def tally (P : Position → Prop) (f : Nat → Position) : Nat → Nat
  | 0 => 0
  | t+1 => tally P f t + ind (P (f t))

theorem tally_add (P : Position → Prop) (f : Nat → Position) (a b : Nat) :
    tally P f (a+b) = tally P f a + tally P (fun q => f (a+q)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change tally P f (a+b) + ind (P (f (a+b))) = tally P f a + (tally P (fun q => f (a+q)) b + ind (P (f (a+b))))
    rw [ih, Nat.add_assoc]

theorem tally_congr (P : Position → Prop) {f g : Nat → Position} (b : Nat) (h : ∀ q, q < b → f q = g q) :
    tally P f b = tally P g b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [tally, ih (fun q hq => h q (by omega)), h b (by omega)]

section Shares
variable {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (k : Nat) (hk : 0 < k)
include A

/-- One round of `Γ_i` by `X_k`. -/
theorem tally_round (P : Position → Prop) (i m : Nat) (hm : m ≤ k) :
    tally P (fun t => pose (ant v σ k hk t)) (k * returnTime v σ i + m * lapLength v σ i) =
      tally P (fun t => pose (ant v σ k hk t)) (k * returnTime v σ i) +
        m * tally P (follow (letters v (board v σ i)) home) (lapLength v σ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, tally_add, ih (by omega), Nat.succ_mul, Nat.add_assoc]
    congr 2
    exact tally_congr P _ fun q hq => ant_pose A k hk i m q (by omega) (Nat.le_of_lt hq)

/-- Corollary 6, for any set of positions: a side, a cell or a region. -/
theorem shares (P : Position → Prop) (i : Nat) :
    tally P (fun t => pose (ant v σ k hk t)) (k * returnTime v σ i) =
      k * tally P (fun t => pose (ant v σ 1 (by omega) t)) (returnTime v σ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := tally_round A k hk P i k (Nat.le_refl _)
    have b := tally_round A 1 (by omega) P i 1 (Nat.le_refl _)
    simp only [Nat.one_mul] at b
    rw [returnTime, Nat.mul_add, a, b, ih, Nat.mul_add]

end Shares

/-! ## Corollary 7: a count modulo `2k` -/

/-- The number of crossings of the side `p` in the first `t` moves. The presence at time 0 is not counted. -/
def crossings (path : Nat → State) (p : Position) : Nat → Nat
  | 0 => 0
  | t+1 => crossings path p t + if pose (path (t+1)) = p then 1 else 0

theorem crossings_eq_tally (path : Nat → State) (p : Position) (t : Nat) (h : pose (path t) = pose (path 0)) :
    crossings path p t = tally (· = p) (fun u => pose (path u)) t := by
  have key : ∀ t, crossings path p t + ind (pose (path 0) = p) =
      tally (· = p) (fun u => pose (path u)) t + ind (pose (path t) = p) := by
    intro t
    induction t with
    | zero => simp [crossings, tally]
    | succ t ih =>
      have e : (if pose (path (t+1)) = p then 1 else 0) = ind (pose (path (t+1)) = p) := by
        by_cases c : pose (path (t+1)) = p <;> simp [ind, c]
      simp only [crossings, tally, e]
      omega
  have := key t
  rw [h] at this
  omega

theorem tally_follow {r : Cell → Rotor} {L : Nat} (C : Closed r L) (p : Position) :
    tally (· = p) (follow r home) L = ind (OnContour r p) := by
  have key : ∀ j, j ≤ L → tally (· = p) (follow r home) j = ind (Seen r j p) := by
    intro j hj
    induction j with
    | zero => exact (ind_false (by rintro ⟨i,hi,_⟩; omega)).symm
    | succ j ih =>
      rw [tally, ih (by omega)]
      by_cases e : follow r home j = p
      · have new : ¬ Seen r j p := by
          rintro ⟨i,hi,e'⟩
          have := C.distinct (by omega) (by omega) (e'.trans e.symm)
          omega
        rw [ind_false new, ind_true e, ind_true (seen_succ.mpr (Or.inr e))]
      · rw [ind_false e, Nat.add_zero]
        apply ind_congr
        rw [seen_succ]
        exact ⟨Or.inl, fun h => h.resolve_right e⟩
  rw [key L (Nat.le_refl _), ind_congr C.seen_iff]

section Count
variable {v : Word} {σ : Cell → Nat} (A : Admissible v σ)
include A

/-- After `i` laps, the start label plus the number of crossings by the base ant is a certificate. -/
theorem certificate_at_return {l : Position → Nat} (K : IsCertificate v σ l) (i : Nat) :
    IsCertificate v (board v σ i) fun p =>
      l p + tally (· = p) (fun t => pose (ant v σ 1 (by omega) t)) (returnTime v σ i) := by
  induction i with
  | zero => exact K
  | succ i ih =>
    have h := certificate_after ih (A.board i).valid (A.board i).closed
    have e : ∀ p, tally (· = p) (fun t => pose (ant v σ 1 (by omega) t)) (returnTime v σ (i+1)) =
        tally (· = p) (fun t => pose (ant v σ 1 (by omega) t)) (returnTime v σ i) +
          ind (OnContour (letters v (board v σ i)) p) := by
      intro p
      have b := tally_round A 1 (by omega) (· = p) i 1 (Nat.le_refl _)
      simp only [Nat.one_mul] at b
      rw [returnTime, b, ← tally_follow (A.board i).closed p]
      rfl
    simp only [e, ← Nat.add_assoc]
    exact h

/-- At every return the board of `X_k` shows the letters of `σ_i`. -/
theorem shown_letters (k : Nat) (hk : 0 < k) (i m : Nat) (hm : m < k) :
    shown (dilate v (2*k) (by omega)) (ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i)) =
      letters v (board v σ i) := by
  funext x
  unfold shown
  have B := A.board i
  obtain ⟨l,K⟩ := B.certified
  rw [states A k hk i m (Nat.le_of_lt hm) x, base_at_return A i, letter_dilate]
  simp only [start]
  have quot : (k * board v σ i x + m * passes (letters v (board v σ i)) x) % (2*k*v.turns.length) / (2*k) =
      board v σ i x / 2 := by
    have few : m * passes (letters v (board v σ i)) x < k * passes (letters v (board v σ i)) x ∨
        m * passes (letters v (board v σ i)) x = 0 := by
      by_cases c : passes (letters v (board v σ i)) x = 0
      · exact Or.inr (by rw [c, Nat.mul_zero])
      · exact Or.inl (Nat.mul_lt_mul_of_pos_right hm (Nat.pos_of_ne_zero c))
    obtain ⟨small,q⟩ := frozen_letter k (board v σ i x) (passes (letters v (board v σ i)) x)
      (m * passes (letters v (board v σ i)) x) v.turns.length hk (B.valid x) (passes_le_two _ _)
      (even_of_two_passes K x) few
    rw [Nat.mod_eq_of_lt small, q]
  rw [quot]
  rfl

/-- Corollary 7. At a return of `X_k`, the number of crossings of a side plus `k` times the start label is
constant modulo `2k` along the contours of the letters that the board of `X_k` then shows. -/
theorem count_mod {l : Position → Nat} (K : IsCertificate v σ l) (k : Nat) (hk : 0 < k) (t : Nat)
    (ht : pose (ant v σ k hk t) = home) (p : Position) (hp : Proper p) :
    let p' := next (shown (dilate v (2*k) (by omega)) (ant v σ k hk t)) p
    (crossings (ant v σ k hk) p' t + k * l p') % (2*k) = (crossings (ant v σ k hk) p t + k * l p) % (2*k) := by
  obtain ⟨i,m,hm,rfl⟩ := (home_iff A k hk t).mp ht
  rw [shown_letters A k hk i m hm]
  have C := (A.board i).closed
  have count : ∀ q, crossings (ant v σ k hk) q (k * returnTime v σ i + m * lapLength v σ i) + k * l q =
      m * ind (OnContour (letters v (board v σ i)) q) +
        k * (l q + tally (· = q) (fun t => pose (ant v σ 1 (by omega) t)) (returnTime v σ i)) := by
    intro q
    have ft : tally (· = q) (follow (letters v (board v σ i)) home) (lapLength v σ i) =
        ind (OnContour (letters v (board v σ i)) q) := tally_follow C q
    rw [crossings_eq_tally _ q _ ht, tally_round A k hk _ i m (Nat.le_of_lt hm), shares A k hk, ft, Nat.mul_add]
    omega
  have along := (certificate_at_return A K i).along p hp
  simp only [count, ind_congr C.on_next]
  have scale : ∀ a : Nat, k * a % (2*k) = k * (a % 2) := fun a => by
    rw [Nat.mul_comm 2 k, Nat.mul_mod_mul_left]
  rw [Nat.add_mod, scale, along, ← scale, ← Nat.add_mod]

/-- Corollary 8, for a cell met `c` times by the current contour: its state is `m c` modulo `k`. -/
theorem state_mod (k : Nat) (hk : 0 < k) (i m : Nat) (hm : m ≤ k) (x : Cell) :
    (ant v σ k hk (k * returnTime v σ i + m * lapLength v σ i)).symbols x % k =
      m * passes (letters v (board v σ i)) x % k := by
  rw [states A k hk i m hm x, base_at_return A i,
    Nat.mod_mod_of_dvd _ (Nat.dvd_trans (Nat.dvd_mul_left k 2) (Nat.dvd_mul_right _ _))]
  exact Nat.mul_add_mod _ _ _

end Count

/-- Corollary 6 for the crossings of one side. -/
theorem shares_crossings {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (k : Nat) (hk : 0 < k) (p : Position)
    (i : Nat) : crossings (ant v σ k hk) p (k * returnTime v σ i) =
      k * crossings (ant v σ 1 (by omega)) p (returnTime v σ i) := by
  have h1 : pose (ant v σ k hk (k * returnTime v σ i)) = home := (home_iff A k hk _).mpr ⟨i, 0, hk, by simp⟩
  have h2 : pose (ant v σ 1 (by omega) (returnTime v σ i)) = home :=
    (home_iff A 1 (by omega) _).mpr ⟨i, 0, by omega, by simp⟩
  rw [crossings_eq_tally _ p _ h1, crossings_eq_tally _ p _ h2]
  exact shares A k hk (· = p) i

/-- Corollary 7 for even starts, with no label. -/
theorem count_mod_even {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (even : ∀ x, σ x % 2 = 0)
    (k : Nat) (hk : 0 < k) (t : Nat) (ht : pose (ant v σ k hk t) = home) (p : Position) (hp : Proper p) :
    crossings (ant v σ k hk) (next (shown (dilate v (2*k) (by omega)) (ant v σ k hk t)) p) t % (2*k) =
      crossings (ant v σ k hk) p t % (2*k) := by
  simpa only [Nat.mul_zero, Nat.add_zero] using count_mod A (even_certificate even) k hk t ht p hp

/-- On the board 0, `X_k` is the blank walker of the repeated word. -/
theorem ant_blank (v : Word) (k : Nat) (hk : 0 < k) :
    ant v (fun _ => 0) k hk = orbit (dilate v (2*k) (by omega)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step _) ih

/-- Corollary 7 for the blank walker of the word with letters repeated `2k` times. -/
theorem count_mod_blank (v : Word) (k : Nat) (hk : 0 < k) (t : Nat)
    (ht : pose (orbit (dilate v (2*k) (by omega)) t) = home) (p : Position) (hp : Proper p) :
    crossings (orbit (dilate v (2*k) (by omega)))
        (next (shown (dilate v (2*k) (by omega)) (orbit (dilate v (2*k) (by omega)) t)) p) t % (2*k) =
      crossings (orbit (dilate v (2*k) (by omega))) p t % (2*k) := by
  have pos : 0 < 2 * v.turns.length := Nat.mul_pos (by omega) (List.length_pos_iff.mpr v.nonempty)
  have := count_mod_even (uniform_start v 0 pos) (fun _ => rfl) k hk t (by rw [ant_blank]; exact ht) p hp
  simpa only [ant_blank] using this

end TurmiteLean.EvenDilation
