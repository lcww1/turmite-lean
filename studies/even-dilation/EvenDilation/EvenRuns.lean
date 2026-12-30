import EvenDilation.Corollaries
import EvenDilation.Mirror

/-!
# Blank starts of words whose cyclic runs all have even length

The statements here are about `Highways.orbit`, the literal walker from the blank plane.
-/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-- The letters of `u`, repeated for ever. -/
def cyclic (u : Word) (i : Nat) : Rotor := letter u (i % u.turns.length)

/-- The length of every cyclic run is a multiple of `g`. The letter changes after `i` and next after `j`, so the
letters `i+1, …, j` are one run, of length `j - i`. A word with a single letter is one run of its whole length. -/
def RunsDivisible (g : Nat) (u : Word) : Prop :=
  g ∣ u.turns.length ∧ ∀ i j, i < j → cyclic u i ≠ cyclic u (i+1) → cyclic u j ≠ cyclic u (j+1) →
    (∀ m, i < m → m < j → cyclic u m = cyclic u (m+1)) → g ∣ j - i

/-- Every cyclic run has even length. -/
abbrev EvenRuns (u : Word) : Prop := RunsDivisible 2 u

theorem length_pos (u : Word) : 0 < u.turns.length := List.length_pos_iff.mpr u.nonempty

theorem changes_apart {g : Nat} {u : Word} (h : RunsDivisible g u) (d : Nat) : ∀ i,
    cyclic u i ≠ cyclic u (i+1) → cyclic u (i+d) ≠ cyclic u (i+d+1) → g ∣ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hi hd
    by_cases zero : d = 0
    · subst zero; exact Nat.dvd_zero g
    · by_cases between : ∃ m, i < m ∧ m < i+d ∧ cyclic u m ≠ cyclic u (m+1)
      · obtain ⟨m,h1,h2,hm⟩ := between
        have a := ih (m-i) (by omega) i hi (by rw [show i+(m-i) = m by omega]; exact hm)
        have b := ih (i+d-m) (by omega) m hm (by rw [show m+(i+d-m) = i+d by omega]; exact hd)
        have c := Nat.dvd_add a b
        rwa [show m-i+(i+d-m) = d by omega] at c
      · have := h.2 i (i+d) (by omega) hi hd (fun m h1 h2 =>
          Classical.byContradiction fun ne => between ⟨m,h1,h2,ne⟩)
        rwa [show i+d-i = d by omega] at this

/-- The letters fall into equal pairs, starting at index 0 or at index 1. -/
theorem paired {u : Word} (h : EvenRuns u) :
    ∃ e, e < 2 ∧ ∀ a, cyclic u (2*a+e) = cyclic u (2*a+e+1) := by
  by_cases some_change : ∃ b, cyclic u b ≠ cyclic u (b+1)
  · obtain ⟨b,hb⟩ := some_change
    refine ⟨(b+1)%2, Nat.mod_lt _ (by omega), fun a => Classical.byContradiction fun ne => ?_⟩
    rcases Nat.le_total b (2*a+(b+1)%2) with le | le
    · have := changes_apart h (2*a+(b+1)%2-b) b hb (by
        rw [show b+(2*a+(b+1)%2-b) = 2*a+(b+1)%2 by omega]; exact ne)
      omega
    · have := changes_apart h (b-(2*a+(b+1)%2)) (2*a+(b+1)%2) ne (by
        rw [show 2*a+(b+1)%2+(b-(2*a+(b+1)%2)) = b by omega]; exact hb)
      omega
  · exact ⟨0, by omega, fun a => Classical.byContradiction fun ne => some_change ⟨_, ne⟩⟩

theorem cyclic_of_lt (u : Word) {i : Nat} (h : i < u.turns.length) : cyclic u i = letter u i := by
  rw [cyclic, Nat.mod_eq_of_lt h]

/-- Every second letter of `u`. -/
def half (u : Word) (h : 2 ∣ u.turns.length) : Word where
  turns := (List.range (u.turns.length/2)).map fun a => cyclic u (2*a)
  nonempty := by
    intro e
    have l := congrArg List.length e
    have := length_pos u
    simp only [List.length_map, List.length_range, List.length_nil] at l
    omega

theorem half_length (u : Word) (h : 2 ∣ u.turns.length) :
    2 * (half u h).turns.length = u.turns.length := by
  simp only [half, List.length_map, List.length_range]
  omega

theorem letter_half (u : Word) (h : 2 ∣ u.turns.length) (a : Nat) (ha : a < u.turns.length/2) :
    letter (half u h) a = cyclic u (2*a) := by
  simp [letter, half, ha]

/-- State `s` of the word `u` with letters repeated `k` times has the letter of state `s + k e` of the word
`half u` with letters repeated `2k` times. -/
theorem letter_shift {u : Word} (h : 2 ∣ u.turns.length) {e : Nat} (he : e < 2)
    (pairs : ∀ a, cyclic u (2*a+e) = cyclic u (2*a+e+1)) (k : Nat) (hk : 0 < k) (s : Nat)
    (hs : s < k * u.turns.length) :
    letter (dilate u k hk) s =
      letter (dilate (half u h) (2*k) (by omega)) ((s + k*e) % (k * u.turns.length)) := by
  have hN := length_pos u
  rw [letter_dilate, letter_dilate, Nat.mul_comm 2 k, ← Nat.div_div_eq_div_mul]
  have hi : s/k < u.turns.length := Nat.div_lt_of_lt_mul hs
  have quot : (s + k*e) % (k * u.turns.length) / k = (s/k + e) % u.turns.length := by
    rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hk]
  rw [quot, ← cyclic_of_lt u hi]
  generalize s/k = i at hi ⊢
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hi, letter_half u h _ (by omega)]
    have p := pairs (i/2)
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · congr 1; omega
    · rw [show i = 2*(i/2)+0+1 by omega, ← p]
      congr 1; omega
  · by_cases top : i+1 = u.turns.length
    · rw [top, Nat.mod_self, letter_half u h _ (by omega)]
      have p := pairs ((i-1)/2)
      rw [show 2*((i-1)/2)+1 = i by omega, top] at p
      rw [p]
      simp only [cyclic, Nat.mod_self, Nat.zero_div, Nat.mul_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega), letter_half u h _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with c | c
      · congr 1; omega
      · have p := pairs (i/2)
        rw [show 2*(i/2)+1 = i by omega] at p
        rw [p]
        congr 1; omega

/-- Two walkers whose letters agree after a shift of the states move together. -/
theorem shifted_run (w w' : Word) (M c : Nat) (hw : w.turns.length = M) (hw' : w'.turns.length = M)
    (letters : ∀ s, s < M → letter w s = letter w' ((s+c) % M)) (t : Nat) :
    pose (orbit w t) = pose (run w' (start fun _ => c % M) t) ∧
      ∀ x, (run w' (start fun _ => c % M) t).symbols x = ((orbit w t).symbols x + c) % M := by
  induction t with
  | zero => exact ⟨rfl, fun x => by simp [run, start, orbit, blank]⟩
  | succ t ih =>
    obtain ⟨same,states⟩ := ih
    have cell : (orbit w t).cell = (run w' (start fun _ => c % M) t).cell := congrArg Prod.fst same
    have heading : (orbit w t).heading = (run w' (start fun _ => c % M) t).heading := congrArg Prod.snd same
    have small : (orbit w t).symbols (orbit w t).cell < M := by
      rw [← hw]; exact orbit_symbol_lt w t _
    have read := letters _ small
    unfold letter at read
    constructor
    · simp only [orbit, run, pose, step, State.read]
      rw [← cell, ← heading, states, read]
    · intro x
      simp only [orbit, run, step, State.read]
      rw [← cell, hw, hw']
      split
      · rw [states]
        simp only [Nat.mod_add_mod]
        congr 1
        omega
      · exact states x

/-- The blank walker of the repeated word is `X_k` for the word `half u`, on the constant board `k e`. Both
boards show the same letters. -/
theorem blank_is_ant {u : Word} (hu : EvenRuns u) :
    ∃ e, e < 2 ∧ Admissible (half u hu.1) (fun _ => e) ∧ ∀ (k : Nat) (hk : 0 < k) (t : Nat),
      pose (orbit (dilate u k hk) t) = pose (ant (half u hu.1) (fun _ => e) k hk t) ∧
      ∀ x, (ant (half u hu.1) (fun _ => e) k hk t).symbols x =
        ((orbit (dilate u k hk) t).symbols x + k*e) % (k * u.turns.length) ∧
        shown (dilate (half u hu.1) (2*k) (by omega)) (ant (half u hu.1) (fun _ => e) k hk t) x =
          shown (dilate u k hk) (orbit (dilate u k hk) t) x := by
  obtain ⟨e,he,pairs⟩ := paired hu
  have two := half_length u hu.1
  have hN := length_pos u
  have hN2 : 2 ≤ u.turns.length := Nat.le_of_dvd hN hu.1
  refine ⟨e, he, uniform_start _ e (by omega), ?_⟩
  intro k hk t
  have small : k*e % (k * u.turns.length) = k*e := Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)
  have := shifted_run (dilate u k hk) (dilate (half u hu.1) (2*k) (by omega)) (k * u.turns.length) (k*e)
    (length_dilate _ _ _) (by rw [length_dilate, Nat.mul_comm 2 k, Nat.mul_assoc, two])
    (letter_shift hu.1 he pairs k hk) t
  rw [small] at this
  refine ⟨this.1, fun x => ⟨this.2 x, ?_⟩⟩
  have lt := orbit_symbol_lt (dilate u k hk) t x
  rw [length_dilate] at lt
  unfold shown
  rw [letter_shift hu.1 he pairs k hk _ lt, ← this.2 x]
  rfl

theorem dilate_one (u : Word) (h : 0 < 1) : dilate u 1 h = u := by
  obtain ⟨l,hl⟩ := u
  simp only [dilate, Word.mk.injEq]
  clear hl
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

theorem cancel_mod {a b c M : Nat} (hc : c ≤ M) (h : (a+c) % M = (b+c) % M) : a % M = b % M := by
  have key : ∀ z, ((z+c) % M + (M-c)) % M = z % M := fun z => by
    rw [Nat.mod_add_mod, show z+c+(M-c) = z+M by omega, Nat.add_mod_right]
  rw [← key a, ← key b, h]

/-- **Even dilation, from the blank plane.** Let every cyclic run of `u` have even length. There are times
`T 0 = 0`, `T (i+1) = T i + L i` with `L i > 0` such that, for the blank walker of `u`, the times in
`[T i, T i + L i]` at which it is at the origin facing north are exactly the two ends, and between them it goes once
round the contour of the letters that its board shows at time `T i`. For every `k ≥ 1`, the
blank walker of `u` with every letter repeated `k` times makes the moves of lap `i` in each of `k` consecutive
rounds, starting at time `k T i`. After `m ≤ k` rounds the state of each cell is `k` times its state for `u` at
time `T i`, plus `m` times the number of steps that `u` takes there during lap `i`. -/
theorem even_dilation {u : Word} (hu : EvenRuns u) :
    ∃ T L : Nat → Nat, T 0 = 0 ∧ ∀ i,
      0 < L i ∧ T (i+1) = T i + L i ∧
      (∀ q, q ≤ L i → (pose (orbit u (T i + q)) = home ↔ q = 0 ∨ q = L i)) ∧
      (∀ q, q ≤ L i → pose (orbit u (T i + q)) = follow (shown u (orbit u (T i))) home q) ∧
      ∀ (k : Nat) (hk : 0 < k),
        (∀ m q, m < k → q ≤ L i →
          pose (orbit (dilate u k hk) (k * T i + m * L i + q)) = pose (orbit u (T i + q))) ∧
        (∀ m, m ≤ k → ∀ x, (orbit (dilate u k hk) (k * T i + m * L i)).symbols x =
          (k * (orbit u (T i)).symbols x +
            m * tally (fun p => p.1 = x) (fun q => pose (orbit u (T i + q))) (L i)) %
              (k * u.turns.length)) ∧
        (∀ x, (orbit (dilate u k hk) (k * T i)).symbols x = k * (orbit u (T i)).symbols x) := by
  obtain ⟨e,he,A,same⟩ := blank_is_ant hu
  have hN := length_pos u
  have hN2 : 2 ≤ u.turns.length := Nat.le_of_dvd hN hu.1
  have base : ∀ t, pose (orbit u t) = pose (ant (half u hu.1) (fun _ => e) 1 (by omega) t) ∧
      ∀ x, (ant (half u hu.1) (fun _ => e) 1 (by omega) t).symbols x =
        ((orbit u t).symbols x + e) % u.turns.length ∧
        shown (dilate (half u hu.1) 2 (by omega)) (ant (half u hu.1) (fun _ => e) 1 (by omega) t) x =
          shown u (orbit u t) x := by
    intro t
    have := same 1 (by omega) t
    simpa only [dilate_one, Nat.one_mul] using this
  refine ⟨returnTime (half u hu.1) (fun _ => e), lapLength (half u hu.1) (fun _ => e), rfl, fun i => ?_⟩
  have lap := laps A i
  refine ⟨lap.1, rfl, fun q hq => by rw [(base _).1]; exact lap.2.2.2.1 q hq, fun q hq => ?_, fun k hk => ?_⟩
  · have s := shown_letters A 1 (by omega) i 0 (by omega)
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at s
    have b : shown u (orbit u (returnTime (half u hu.1) (fun _ => e) i)) =
        letters (half u hu.1) (board (half u hu.1) (fun _ => e) i) := by
      rw [← s]
      exact funext fun x => ((base _).2 x).2.symm
    rw [(base _).1, base_pose A i q hq, b]
  have intermediate : ∀ m, m ≤ k → ∀ x,
      (orbit (dilate u k hk) (k * returnTime (half u hu.1) (fun _ => e) i +
        m * lapLength (half u hu.1) (fun _ => e) i)).symbols x =
      (k * (orbit u (returnTime (half u hu.1) (fun _ => e) i)).symbols x +
        m * tally (fun p => p.1 = x)
          (fun q => pose (orbit u (returnTime (half u hu.1) (fun _ => e) i + q)))
          (lapLength (half u hu.1) (fun _ => e) i)) % (k * u.turns.length) := by
    intro m hm x
    have C := (A.board i).closed
    have steps : tally (fun p => p.1 = x)
        (fun q => pose (orbit u (returnTime (half u hu.1) (fun _ => e) i + q)))
        (lapLength (half u hu.1) (fun _ => e) i) =
        passes (letters (half u hu.1) (board (half u hu.1) (fun _ => e) i)) x := by
      rw [tally_congr _ _ (fun q hq => ((base _).1.trans (base_pose A i q (Nat.le_of_lt hq)))),
        ← C.visits_full]
      have key : ∀ j, j ≤ lapLength (half u hu.1) (fun _ => e) i →
          tally (fun p => p.1 = x) (follow (letters (half u hu.1) (board (half u hu.1) (fun _ => e) i)) home) j =
            visits (letters (half u hu.1) (board (half u hu.1) (fun _ => e) i)) j x := by
        intro j hj
        induction j with
        | zero => exact (visits_zero _ x).symm
        | succ j ih =>
          rw [tally, ih (by omega), C.visits_succ (show j < _ from hj) x]
          congr 1
          by_cases c : x = (follow (letters (half u hu.1) (board (half u hu.1) (fun _ => e) i)) home j).1
          · rw [ind_true c.symm, ite_eq_left c]
          · rw [ind_false (fun hh => c hh.symm), ite_eq_right c]
      exact key _ (Nat.le_refl _)
    have a := states A k hk i m hm x
    rw [((same k hk _).2 x).1, ((base _).2 x).1, base_at_return A i] at a
    simp only [start] at a
    rw [steps]
    have len : 2*k*(half u hu.1).turns.length = k * u.turns.length := by
      rw [Nat.mul_comm 2 k, Nat.mul_assoc, half_length]
    rw [len, ← Nat.mul_mod_mul_left, Nat.mod_add_mod, Nat.mul_add,
      show ∀ a b c : Nat, a + b + c = a + c + b by omega] at a
    have r := cancel_mod (Nat.mul_le_mul_left k (by omega)) a
    have small := orbit_symbol_lt (dilate u k hk) (k * returnTime (half u hu.1) (fun _ => e) i +
      m * lapLength (half u hu.1) (fun _ => e) i) x
    rw [length_dilate] at small
    rw [Nat.mod_eq_of_lt small] at r
    exact r
  refine ⟨?_, intermediate, ?_⟩
  · intro m q hm hq
    rw [(same k hk _).1, (base _).1]
    exact dilation A k hk i m q hm hq
  · intro x
    have := intermediate 0 (Nat.zero_le _) x
    simp only [Nat.zero_mul, Nat.add_zero] at this
    rw [this]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (orbit_symbol_lt u _ x) hk)

/-- The opening paragraph of the draft: every word with doubled letters has even runs. -/
theorem evenRuns_double (v : Word) : EvenRuns (dilate v 2 (by decide)) := by
  have len := length_dilate v 2 (by decide)
  refine ⟨⟨_, len⟩, fun i j _ hi hj _ => ?_⟩
  have pair : ∀ a, a % 2 = 0 → cyclic (dilate v 2 (by decide)) a = cyclic (dilate v 2 (by decide)) (a+1) := by
    intro a ha
    simp only [cyclic, len, letter_dilate]
    congr 1
    have n := length_pos v
    have e : (a+1) % (2 * v.turns.length) = a % (2 * v.turns.length) + 1 := by
      have b := Nat.mod_lt a (show 0 < 2 * v.turns.length by omega)
      have c : a % (2 * v.turns.length) % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]; exact ha
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * v.turns.length by omega), Nat.mod_eq_of_lt (by omega)]
    have c : a % (2 * v.turns.length) % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]; exact ha
    omega
  have a : i % 2 ≠ 0 := fun c => hi (pair i c)
  have b : j % 2 ≠ 0 := fun c => hj (pair j c)
  omega

theorem dilate_dilate (v : Word) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    dilate (dilate v a ha) b hb = dilate v (a*b) (Nat.mul_pos ha hb) := by
  have h : ∀ (x y : Word), x.turns = y.turns → x = y := by
    rintro ⟨x,_⟩ ⟨y,_⟩ e
    cases e
    rfl
  apply h
  apply List.ext_getElem?
  intro s
  simp only [dilate, getElem?_flatMap_replicate _ _ hb, getElem?_flatMap_replicate _ _ ha,
    getElem?_flatMap_replicate _ _ (Nat.mul_pos ha hb), Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- Aligned block boundaries suffice, even when the initial run continues across index zero. -/
theorem dilate_of_boundaries {g : Nat} (hg : 0 < g) {u : Word} (divides : g ∣ u.turns.length)
    (change : ∀ b, cyclic u b ≠ cyclic u (b+1) → g ∣ b+1) : ∃ v, u = dilate v g hg := by
  have hN := length_pos u
  have block : ∀ a r, r < g → cyclic u (g*a+r) = cyclic u (g*a) := by
    intro a r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [← ih (by omega)]
      apply Classical.byContradiction
      intro ne
      have d := change (g*a+r) (fun e => ne e.symm)
      rw [Nat.add_assoc] at d
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (Nat.dvd_mul_right g a)).mp d)
      omega
  obtain ⟨n,hn⟩ := divides
  have n0 : n ≠ 0 := fun e => by rw [e, Nat.mul_zero] at hn; omega
  refine ⟨⟨(List.range n).map (fun a => cyclic u (g*a)), by simp [n0]⟩, ?_⟩
  have ext : ∀ (x y : Word), x.turns = y.turns → x = y := by
    rintro ⟨x,_⟩ ⟨y,_⟩ e
    cases e
    rfl
  apply ext
  apply List.ext_getElem?
  intro s
  simp only [dilate, getElem?_flatMap_replicate _ _ hg]
  by_cases hs : s < u.turns.length
  · have q : s/g < n := Nat.div_lt_of_lt_mul (by rw [← hn]; exact hs)
    have e := block (s/g) (s%g) (Nat.mod_lt _ hg)
    rw [Nat.div_add_mod, cyclic_of_lt u hs] at e
    simp only [List.getElem?_map, List.getElem?_range q, Option.map_some, ← e, letter,
      List.getElem?_eq_getElem hs, Option.getD_some]
  · have q : n ≤ s/g := (Nat.le_div_iff_mul_le hg).mpr (by rw [Nat.mul_comm, ← hn]; omega)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using q)]

/-- If every cyclic run of `u` is a multiple of `g` and the first run starts at the first letter, then `u` is a
word with every letter repeated `g` times. -/
theorem dilate_of_runs {g : Nat} (hg : 0 < g) {u : Word} (h : RunsDivisible g u)
    (first : cyclic u (u.turns.length - 1) ≠ cyclic u u.turns.length ∨ ∀ i, cyclic u i = cyclic u (i+1)) :
    ∃ v, u = dilate v g hg := by
  have hN := length_pos u
  have change : ∀ b, cyclic u b ≠ cyclic u (b+1) → g ∣ b+1 := by
    intro b hb
    rcases first with top | none
    · have top' : cyclic u (u.turns.length-1) ≠ cyclic u (u.turns.length-1+1) := by
        rw [Nat.sub_add_cancel hN]; exact top
      rcases Nat.le_total b (u.turns.length-1) with le | le
      · have d := changes_apart h (u.turns.length-1-b) b hb (by
          rw [show b+(u.turns.length-1-b) = u.turns.length-1 by omega]; exact top')
        have := Nat.dvd_sub h.1 d
        rwa [show u.turns.length-(u.turns.length-1-b) = b+1 by omega] at this
      · have d := changes_apart h (b-(u.turns.length-1)) (u.turns.length-1) top' (by
          rw [show u.turns.length-1+(b-(u.turns.length-1)) = b by omega]; exact hb)
        have := Nat.dvd_add h.1 d
        rwa [show u.turns.length+(b-(u.turns.length-1)) = b+1 by omega] at this
    · exact absurd (none b) hb
  exact dilate_of_boundaries hg h.1 change

/-- The "count mod g" statement of section 6 for words whose first run starts at the first letter. Let `g` be even
and let every cyclic run of `u` be a multiple of `g`. At every return of the blank walker, the number of crossings
is constant modulo `g` along the contours that its board shows. -/
theorem count_mod_runs {g : Nat} (hg : 0 < g) (even : 2 ∣ g) {u : Word} (h : RunsDivisible g u)
    (first : cyclic u (u.turns.length - 1) ≠ cyclic u u.turns.length ∨ ∀ i, cyclic u i = cyclic u (i+1))
    (t : Nat) (ht : pose (orbit u t) = home) (p : Position) (hp : Proper p) :
    crossings (orbit u) (next (shown u (orbit u t)) p) t % g = crossings (orbit u) p t % g := by
  obtain ⟨v,rfl⟩ := dilate_of_runs hg h first
  obtain ⟨k,rfl⟩ := even
  exact count_mod_blank v k (by omega) t ht p hp

/-- For either pairing phase of an even-run base word, its k-fold expansion has a crossing
invariant modulo 2k. The initial label is zero or a fixed corner label. See Phase.lean for the exact scope. -/
theorem count_mod_shifted {u : Word} (hu : EvenRuns u) :
    ∃ l : Position → Nat, (l = (fun _ => 0) ∨ ∃ a, l = cornerLabel a) ∧
      ∀ (k : Nat) (hk : 0 < k) (t : Nat), pose (orbit (dilate u k hk) t) = home → ∀ p, Proper p →
        (crossings (orbit (dilate u k hk)) (next (shown (dilate u k hk) (orbit (dilate u k hk) t)) p) t +
            k * l (next (shown (dilate u k hk) (orbit (dilate u k hk) t)) p)) % (2*k) =
          (crossings (orbit (dilate u k hk)) p t + k * l p) % (2*k) := by
  obtain ⟨e,_,A,same⟩ := blank_is_ant hu
  refine ⟨uniformLabel (half u hu.1) e, ?_, ?_⟩
  · unfold uniformLabel
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  · intro k hk t ht p hp
    have cr : ∀ q t, crossings (orbit (dilate u k hk)) q t =
        crossings (ant (half u hu.1) (fun _ => e) k hk) q t := by
      intro q t
      induction t with
      | zero => rfl
      | succ t ih => simp only [crossings, ih, (same k hk _).1]
    have sh : shown (dilate u k hk) (orbit (dilate u k hk) t) =
        shown (dilate (half u hu.1) (2*k) (by omega)) (ant (half u hu.1) (fun _ => e) k hk t) :=
      funext fun x => ((same k hk t).2 x).2.symm
    rw [sh]
    simp only [cr]
    exact count_mod A (uniform_certificate _ e) k hk t (by rw [← (same k hk t).1]; exact ht) p hp

theorem evenRuns_no_highway {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k) :
    ¬ Highway fun t => (orbit (dilate u k hk) t).cell := by
  obtain ⟨e,_,A,same⟩ := blank_is_ant hu
  have : (fun t => (orbit (dilate u k hk) t).cell) = fun t => (ant (half u hu.1) (fun _ => e) k hk t).cell :=
    funext fun t => congrArg Prod.fst (same k hk t).1
  rw [this]
  exact no_highway A k hk

/-- `V₁(⌊t/k⌋) ⊆ V_k(t) ⊆ V₁(t)` from the blank plane. -/
theorem evenRuns_footprint {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k) (t : Nat) (x : Cell) :
    (Visited (orbit u) (t/k) x → Visited (orbit (dilate u k hk)) t x) ∧
    (Visited (orbit (dilate u k hk)) t x → Visited (orbit u) t x) := by
  obtain ⟨e,_,A,same⟩ := blank_is_ant hu
  have one : ∀ s, Visited (orbit u) s x ↔ Visited (ant (half u hu.1) (fun _ => e) 1 (by omega)) s x := by
    intro s
    have h := fun t => (same 1 (by omega) t).1
    simp only [dilate_one] at h
    constructor <;> rintro ⟨w,hw,ew⟩
    · exact ⟨w, hw, (congrArg Prod.fst (h w)).symm.trans ew⟩
    · exact ⟨w, hw, (congrArg Prod.fst (h w)).trans ew⟩
  have many : Visited (orbit (dilate u k hk)) t x ↔ Visited (ant (half u hu.1) (fun _ => e) k hk) t x := by
    constructor <;> rintro ⟨w,hw,ew⟩
    · exact ⟨w, hw, (congrArg Prod.fst (same k hk w).1).symm.trans ew⟩
    · exact ⟨w, hw, (congrArg Prod.fst (same k hk w).1).trans ew⟩
  rw [one, one, many]
  exact footprint_sandwich A k hk t x

/-- Corollary 9: if the start is mirror symmetric, so is the board of `X_k` at every return. -/
theorem mirror_at_return {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (h : ∀ x, σ (mirror x) = σ x)
    (k : Nat) (hk : 0 < k) (t : Nat) (ht : pose (ant v σ k hk t) = home) (x : Cell) :
    (ant v σ k hk t).symbols (mirror x) = (ant v σ k hk t).symbols x := by
  obtain ⟨i,m,hm,rfl⟩ := (home_iff A k hk t).mp ht
  have hr : ∀ x, letters v (board v σ i) (mirror x) = letters v (board v σ i) x := fun x => by
    simp only [letters, board_mirror A h i x]
  rw [states A k hk i m (Nat.le_of_lt hm), states A k hk i m (Nat.le_of_lt hm), base_at_return A i]
  simp only [start, board_mirror A h i x, passes_mirror (A.board i).closed hr]

/-- Logarithmic spread transfers between literal blank walkers in either pairing phase. -/
theorem evenRuns_logBounded {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k)
    (j : Nat) (hj : 0 < j) (h : LogBounded (orbit (dilate u k hk))) :
    LogBounded (orbit (dilate u j hj)) := by
  obtain ⟨e,_,A,same⟩ := blank_is_ant hu
  have transfer (b : Nat) (hb : 0 < b) :
      LogBounded (orbit (dilate u b hb)) ↔ LogBounded (ant (half u hu.1) (fun _ => e) b hb) := by
    have cell (s : Nat) : (orbit (dilate u b hb) s).cell = (ant (half u hu.1) (fun _ => e) b hb s).cell :=
      congrArg Prod.fst (same b hb s).1
    simp only [LogBounded, Visited, cell]
  exact (transfer j hj).mpr (logBounded_transfer A k hk j hj ((transfer k hk).mp h))

end TurmiteLean.EvenDilation
