import TurmiteLean.Highways.SingleRight.Period

/-!
# Three different onsets for a translated trajectory

Equality of the two tape colours at a translated pair of sites is invariant
once the head positions translate. Both colours are incremented together or
neither is changed. In particular the full-event clock is determined by the
last visit to the fixed disagreement set of the two tapes at the path clock.

The first results use arbitrary turn words on blank. Only the last result uses
the fact that a right turn identifies a unique input colour.
-/

namespace TurmiteLean.Highways.SingleRight.Onset

variable {w : Word} {T p i U m : Nat} {D c : Cell}

def Matched (w : Word) (T p : Nat) (D c : Cell) : Prop :=
  (orbit w (T+p)).symbols (shift c D) = (orbit w T).symbols c

private theorem succ_mod_injective {a b n : Nat} (ha : a < n) (hb : b < n) :
    (a+1) % n = (b+1) % n ↔ a = b := by
  rcases Nat.eq_or_lt_of_le (show a+1 ≤ n by omega) with h | h <;>
    rcases Nat.eq_or_lt_of_le (show b+1 ≤ n by omega) with g | g
  · have : a = b := by omega
    simp [this]
  · rw [h, Nat.mod_self, Nat.mod_eq_of_lt g]; omega
  · rw [g, Nat.mod_self, Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt g]; omega

private theorem shift_inj {a b : Cell} : shift a D = shift b D ↔ a = b := by
  simp [shift, Prod.ext_iff]

theorem invariant (h : PathFrom (orbit w) T p D) (hi : T ≤ i) :
    Matched w i p D c ↔ Matched w T p D c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => rfl
  | succ k ih =>
    let i := T+k
    change Matched w (i+1) p D c ↔ _
    have hi : T ≤ i := Nat.le_add_right _ _
    refine Iff.trans ?_ (ih hi)
    unfold Matched
    rw [Nat.succ_add, orbit, orbit]
    simp only [step, State.read, h i hi, shift_inj]
    by_cases e : c = (orbit w i).cell
    · subst c
      simp only [ite_true]
      exact succ_mod_injective (orbit_symbol_lt _ _ _) (orbit_symbol_lt _ _ _)
    · simp only [e, ↓reduceIte]; rfl

/-- Any position period determines the incoming heading one step later. -/
theorem heading (h : PathFrom (orbit w) T p D) (hi : T < i) :
    (orbit w (i+p)).heading = (orbit w i).heading := by
  cases i with
  | zero => omega
  | succ j =>
    rw [Nat.succ_add]
    have x := h (j+1) (Nat.le_of_lt hi)
    rw [Nat.succ_add] at x
    have go (k : Nat) :
        (orbit w (k+1)).cell = neighbour (orbit w k).cell (orbit w (k+1)).heading := rfl
    rw [go, go j, h j (by omega)] at x
    cases a : (orbit w (j+p+1)).heading <;> cases b : (orbit w (j+1)).heading <;>
      simp [a, b, neighbour, shift] at x ⊢ <;> omega

/-- If the path fails immediately before T, headings cannot already agree at T. -/
theorem heading_not_earlier {t : Nat}
    (now : (orbit w (t+1+p)).cell = shift (orbit w (t+1)).cell D)
    (bad : (orbit w (t+p)).cell ≠ shift (orbit w t).cell D) :
    (orbit w (t+1+p)).heading ≠ (orbit w (t+1)).heading := by
  rw [Nat.succ_add] at *
  intro same
  have go (k : Nat) :
      (orbit w (k+1)).cell = neighbour (orbit w k).cell (orbit w (k+1)).heading := rfl
  rw [go, go t, same] at now
  apply bad
  cases a : (orbit w (t+1)).heading <;>
    simp [a, neighbour, shift, Prod.ext_iff] at now ⊢ <;> omega

theorem read_iff (h : PathFrom (orbit w) T p D) (hi : T ≤ i) :
    (orbit w (i+p)).read = (orbit w i).read ↔ Matched w T p D (orbit w i).cell := by
  rw [← invariant h hi]
  simp only [State.read, Matched, h i hi]

/-- After heading agreement begins, a full-event onset is precisely a cutoff
after which the trajectory avoids all initially mismatched pairs. -/
theorem events_iff (h : PathFrom (orbit w) T p D) (hu : T < U) :
    Events (fun k => orbit w (U+k)) p D ↔
    ∀ i, U ≤ i → Matched w T p D (orbit w i).cell := by
  constructor
  · intro e i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (read_iff h (by omega)).mp (by simpa only [Nat.add_assoc] using e.read k)
  · intro e
    constructor
    · intro k _
      simpa only [Nat.add_assoc] using h (U+k) (by omega)
    · intro k
      simpa only [Nat.add_assoc] using heading (i := U+k) h (by omega)
    · intro k
      simpa only [Nat.add_assoc] using (read_iff (i := U+k) h (by omega)).mpr (e _ (by omega))

private theorem head_bounds (w : Word) (t : Nat) :
    -(t : Int) ≤ (orbit w t).cell.1 ∧ (orbit w t).cell.1 ≤ (t : Int) ∧
    -(t : Int) ≤ (orbit w t).cell.2 ∧ (orbit w t).cell.2 ≤ (t : Int) := by
  induction t with
  | zero => simp [orbit, blank]
  | succ t ih =>
    change -(↑(t+1 : Nat) : Int) ≤ (neighbour (orbit w t).cell (orbit w (t+1)).heading).1 ∧
      (neighbour (orbit w t).cell (orbit w (t+1)).heading).1 ≤ (↑(t+1 : Nat) : Int) ∧
      -(↑(t+1 : Nat) : Int) ≤ (neighbour (orbit w t).cell (orbit w (t+1)).heading).2 ∧
      (neighbour (orbit w t).cell (orbit w (t+1)).heading).2 ≤ (↑(t+1 : Nat) : Int)
    cases (orbit w (t+1)).heading <;> simp only [neighbour] <;> omega

private theorem project (w : Word) (move : D ≠ (0,0)) :
    ∃ f : Cell → Int, (∀ c, f c < f (shift c D)) ∧
      ∀ t : Nat, -(t : Int) ≤ f (orbit w t).cell ∧ f (orbit w t).cell ≤ (t : Int) := by
  simp [Prod.ext_iff] at move
  have dirs : D.1 > 0 ∨ D.1 < 0 ∨ D.2 > 0 ∨ D.2 < 0 := by omega
  rcases dirs with d | d | d | d
  · refine ⟨(·.1), fun c => ?_, fun t => ?_⟩
    · simp [shift]; omega
    · have := head_bounds w t; dsimp; omega
  · refine ⟨fun c => -c.1, fun c => ?_, fun t => ?_⟩
    · simp [shift]; omega
    · have := head_bounds w t; dsimp; omega
  · refine ⟨(·.2), fun c => ?_, fun t => ?_⟩
    · simp [shift]; omega
    · have := head_bounds w t; dsimp; omega
  · refine ⟨fun c => -c.2, fun c => ?_, fun t => ?_⟩
    · simp [shift]; omega
    · have := head_bounds w t; dsimp; omega

private theorem blank_ahead {f : Cell → Int} (bounds : ∀ t, f (orbit w t).cell ≤ (t : Int))
    {t : Nat} (far : (t : Int) < f c) : (orbit w t).symbols c = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ne : c ≠ (orbit w t).cell := fun e => by
      rw [e] at far
      have := bounds t
      omega
    simp only [orbit, step, ne, ↓reduceIte]
    exact ih (by omega)

private theorem escape {x : Nat → Int} (hp : 0 < p) (bound : ∀ t : Nat, -(t : Int) ≤ x t)
    (advance : ∀ i, T ≤ i → x i < x (i+p)) (k : Nat) (start : T+k*p ≤ i) :
    (k : Int) - (↑(T+p : Nat) : Int) ≤ x i := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at start
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < T+p
      · have := bound i; omega
      · have a := advance (i-p) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at a
        have b := ih (i-p) (by omega) (by omega)
        omega
  | succ k ih =>
    rw [Nat.succ_mul] at start
    have a := advance (i-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at a
    have b := ih (i := i-p) (by omega)
    omega

/-- For every literal word on blank, a path that translates by a nonzero
drift gives a full-event period with that same lag and drift. This coarse
explicit bound is independent of the number of colours. -/
theorem moving_path_events (h : PathFrom (orbit w) T p D) (hp : 0 < p)
    (move : D ≠ (0,0)) :
    Events (fun k => orbit w (T + (2*(T+p)+1)*p + k)) p D := by
  obtain ⟨f, stepUp, bounds⟩ := project w move
  have advance : ∀ i, T ≤ i → f (orbit w i).cell < f (orbit w (i+p)).cell := by
    intro i hi
    rw [h i hi]
    exact stepUp _
  refine (events_iff h ?_).mpr ?_
  · rw [Nat.succ_mul]; omega
  intro i hi
  have e := escape (x := fun j => f (orbit w j).cell)
      hp (fun t => (bounds t).1) advance (2*(T+p)+1) hi
  have f0 := stepUp (orbit w i).cell
  have empty := @blank_ahead w (orbit w i).cell f (fun t => (bounds t).2) T (by omega)
  have translated := @blank_ahead w (shift (orbit w i).cell D) f (fun t => (bounds t).2)
      (T+p) (by omega)
  exact translated.trans empty.symm


private theorem right_iff (s : State) :
    s.read = m ↔ (step (word m) s).heading = Parity.turnRight s.heading := by
  simp only [step, turn_rule]
  by_cases h : s.read = m <;> cases hh : s.heading <;>
    simp [h, Parity.turn, Parity.turnLeft, Parity.turnRight]

/-- In a single-right word any mismatched site is left-only throughout the
pose tail. A single matching right turn would identify both colours exactly. -/
theorem mismatch_left (h : PathFrom (orbit (word m)) T p D) (hi : T < i)
    (bad : ¬ Matched (word m) T p D (orbit (word m) i).cell) :
    (orbit (word m) i).read ≠ m ∧ (orbit (word m) (i+p)).read ≠ m := by
  have h0 := heading h hi
  have h1 := heading (i := i+1) h (by omega)
  rw [Nat.succ_add] at h1
  have eq : (orbit (word m) (i+p)).read = m ↔ (orbit (word m) i).read = m := by
    rw [right_iff, right_iff]
    change (orbit (word m) (i+p+1)).heading = _ ↔ (orbit (word m) (i+1)).heading = _
    rw [h0,h1]
  have ne := mt (read_iff h (Nat.le_of_lt hi)).mp bad
  exact ⟨fun r => ne ((eq.mpr r).trans r.symm), fun r => ne (r.trans (eq.mp r).symm)⟩


/-- Number of departures from one site during k consecutive physical moves. -/
def visits (w : Word) (U : Nat) (c : Cell) : Nat → Nat
  | 0 => 0
  | k+1 => visits w U c k + if (orbit w (U+k)).cell = c then 1 else 0

private def budget (m a : Nat) := if a = m+1 then m+1 else m-a

private theorem countdown {a : Nat} (ha : a < m+2) (left : a ≠ m) :
    budget m ((a+1) % (m+2)) + 1 = budget m a := by
  by_cases last : a = m+1
  · subst a
    rw [show m+1+1 = m+2 from rfl, Nat.mod_self]
    simp [budget]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [budget]
    split <;> omega

private def reserve (m p t : Nat) (D c : Cell) := min
  (budget m ((orbit (word m) t).symbols c))
  (budget m ((orbit (word m) (t+p)).symbols (shift c D)))

private theorem reserve_step (h : PathFrom (orbit (word m)) T p D) (hi : T < i)
    (bad : ¬ Matched (word m) T p D c) :
    reserve m p (i+1) D c + (if (orbit (word m) i).cell = c then 1 else 0) =
      reserve m p i D c := by
  by_cases e : (orbit (word m) i).cell = c
  · subst c
    have left := mismatch_left h hi bad
    have bound (j : Nat) : (orbit (word m) j).read < m+2 := by
      rw [← word_length m]
      exact orbit_symbol_lt _ _ _
    have a := countdown (bound i) left.1
    have b := countdown (bound (i+p)) left.2
    simp only [State.read, h i (by omega)] at a b
    unfold reserve
    rw [Nat.succ_add, orbit, orbit]
    simp only [step, State.read, word_length, h i (by omega), ↓reduceIte]
    omega
  · unfold reserve
    rw [Nat.succ_add, orbit, orbit]
    simp only [step, h i (by omega), shift_inj, e, Ne.symm e, ↓reduceIte, Nat.add_zero]

/-- The two distinct colours on a mismatched site cannot both avoid a right
turn for more than n−2 visits. This bound holds over the whole pose tail,
including visits many periods apart. -/
theorem mismatch_visits (h : PathFrom (orbit (word m)) T p D) (hu : T < U)
    (bad : ¬ Matched (word m) T p D c) (k : Nat) :
    visits (word m) U c k ≤ m := by
  have total : reserve m p (U+k) D c + visits (word m) U c k = reserve m p U D c := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [visits]
      have := reserve_step (i := U+j) h (by omega) bad
      rw [← Nat.add_assoc (U) j 1]
      omega
  have ne := mt (invariant h (Nat.le_of_lt hu)).mp bad
  have bound : reserve m p U D c ≤ m := by
    unfold Matched at ne
    unfold reserve budget
    split <;> split <;> omega
  omega


end TurmiteLean.Highways.SingleRight.Onset
