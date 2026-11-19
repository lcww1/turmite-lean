import TurmiteLean.Highways.WordWalker

/-!
# The blank highway shared by every extension of LLRLLR

A finite reference walk records one entry per departure. We couple the physical colour
field to its departure counts. From step 55 the portion at y ≤ −2, together with the
entry cell (2,−1), reproduces itself after 18 steps translated one cell southwest.
All 18 reads lie in this region and its translated copy lies inside it.
-/

namespace TurmiteLean.Highways.LLRLLR

def opening : List Rotor := [.left, .left, .right, .left, .left, .right]

def rule (suffix : List Rotor) : Word := ⟨opening ++ suffix, by simp [opening]⟩

/-- Translation by k copies of the physical period displacement. -/
def southwest (k : Nat) (c : Cell) : Cell := (c.1 - k, c.2 - k)

private theorem southwest_succ (k : Nat) (c : Cell) :
    southwest (k+1) c = southwest k (southwest 1 c) := by
  apply Prod.ext <;> simp [southwest] <;> omega

private theorem southwest_inj {k : Nat} {a b : Cell} :
    southwest k a = southwest k b ↔ a = b := by
  simp [southwest, Prod.ext_iff]

private theorem neighbour_southwest (k : Nat) (c : Cell) (h : Side) :
    neighbour (southwest k c) h = southwest k (neighbour c h) := by
  cases h <;> apply Prod.ext <;> simp [southwest, neighbour] <;> omega

private structure Model where
  cell : Cell
  heading : Side
  history : List Cell

private def Model.count (m : Model) (c : Cell) : Nat := m.history.count c
private def Model.read (m : Model) := m.count m.cell

private def Model.next (m : Model) : Model :=
  let h := Parity.turn (opening[m.read]?.getD .left) m.heading
  ⟨neighbour m.cell h, h, m.cell :: m.history⟩

private def sample : Nat → Model
  | 0 => ⟨(0,0), .north, []⟩
  | t+1 => (sample t).next

/-- Only the indicated region is required to agree. Cells outside may hold any colours. -/
private structure Matches (suffix : List Rotor) (region : Cell → Prop) (k : Nat)
    (s : State) (m : Model) : Prop where
  cell : s.cell = southwest k m.cell
  heading : s.heading = m.heading
  symbols : ∀ c, region c → s.symbols (southwest k c) = m.count c % (rule suffix).turns.length

private theorem read_eq {suffix region k s m} (same : Matches suffix region k s m)
    (inside : region m.cell) (small : m.read < opening.length) : s.read = m.read := by
  have bound : m.read < (rule suffix).turns.length := by
    simp only [rule, List.length_append]; omega
  change s.symbols s.cell = m.count m.cell
  rw [same.cell, same.symbols _ inside]
  exact Nat.mod_eq_of_lt bound

private theorem step_matches {suffix region k s m} (same : Matches suffix region k s m)
    (inside : region m.cell) (small : m.read < opening.length) :
    Matches suffix region k (step (rule suffix) s) m.next := by
  have read := read_eq same inside small
  have rotor : (rule suffix).turns[m.read]? = opening[m.read]? :=
    List.getElem?_append_left small
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, Model.next, read, rotor, same.cell, same.heading, neighbour_southwest]
  · simp only [step, Model.next, read, rotor, same.heading]
  · intro c hc
    by_cases h : c = m.cell
    · subst c
      simp [step, same.cell, read, Model.next, Model.count, Model.read]
    · have neq : southwest k c ≠ s.cell := by simpa [same.cell, southwest_inj] using h
      simpa [step, neq, Model.next, Model.count, List.count_cons, Ne.symm h, h] using same.symbols c hc

/-- Replay n checked reads, starting at any actual time and any translated model time. -/
private theorem replay {suffix region k t a}
    (initial : Matches suffix region k (orbit (rule suffix) t) (sample a)) (n : Nat)
    (valid : ∀ j, j < n → region (sample (a+j)).cell ∧ (sample (a+j)).read < opening.length) :
    Matches suffix region k (orbit (rule suffix) (t+n)) (sample (a+n)) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have h := valid n (by omega)
    exact step_matches (ih (fun j hj => valid j (by omega))) h.1 h.2

private def corridor (c : Cell) : Prop := c.2 ≤ -2 ∨ c = (2,-1)

private instance (c : Cell) : Decidable (corridor c) := by unfold corridor; infer_instance

-- The closed checks reduce the finite walk inside the kernel.
set_option maxRecDepth 8192

private theorem short_reads : ∀ j : Fin 73, (sample j.val).read < 6 := by decide
private theorem block_inside : ∀ j : Fin 18, corridor (sample (55+j.val)).cell := by decide

private theorem from_blank (suffix : List Rotor) (j : Nat) (hj : j ≤ 73) :
    Matches suffix (fun _ => True) 0 (orbit (rule suffix) j) (sample j) := by
  have zero : Matches suffix (fun _ => True) 0 (orbit (rule suffix) 0) (sample 0) :=
    ⟨rfl, rfl, by intro c _; simp [blank, orbit, sample, Model.count]⟩
  simpa only [Nat.zero_add] using replay zero j (fun i hi =>
    ⟨True.intro, by simpa only [Nat.zero_add, show opening.length = 6 from rfl] using short_reads ⟨i, by omega⟩⟩)

/-- Pull back a post-period cell to its coordinates one block earlier. -/
private def northeast (c : Cell) : Cell := (c.1+1,c.2+1)

private theorem northeast_southwest (c : Cell) : northeast (southwest 1 c) = c := by
  simp [northeast, southwest]

/-- Check the union of the two finite supports. Everywhere else in the corridor both
counts are zero, so the reset holds even on sites that have never been visited. -/
private theorem count_reset (c : Cell) (hc : corridor c) :
    (sample 73).count (southwest 1 c) = (sample 55).count c := by
  let support := (sample 55).history ++ (sample 73).history.map northeast
  have checked : ∀ a ∈ support, corridor a →
      (sample 73).count (southwest 1 a) = (sample 55).count a := by
    dsimp only [support]
    decide
  by_cases member : c ∈ support
  · exact checked c member hc
  · have old : c ∉ (sample 55).history := fun h => member (List.mem_append_left _ h)
    have new : southwest 1 c ∉ (sample 73).history := by
      intro h
      apply member
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, northeast_southwest c⟩)
    simp [Model.count, List.count_eq_zero_of_not_mem old, List.count_eq_zero_of_not_mem new]

private theorem block_start (suffix : List Rotor) (k : Nat) :
    Matches suffix corridor k (orbit (rule suffix) (55+18*k)) (sample 55) := by
  induction k with
  | zero =>
    have base := from_blank suffix 55 (by decide)
    exact ⟨base.cell, base.heading, fun c _ => base.symbols c True.intro⟩
  | succ k ih =>
    have after := replay ih 18 (fun i hi =>
      ⟨block_inside ⟨i,hi⟩, short_reads ⟨55+i,by omega⟩⟩)
    have pos : (sample 73).cell = southwest 1 (sample 55).cell := by decide
    have dir : (sample 73).heading = (sample 55).heading := by decide
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨after.cell.trans ?_, after.heading.trans dir, ?_⟩
    · rw [southwest_succ, ← pos]
    · intro c hc
      rw [southwest_succ, after.symbols]
      · rw [count_reset c hc]
      · left
        change c.2 - 1 ≤ -2
        rcases hc with hy | rfl
        · omega
        · decide

/-- Exact head, incoming heading and old physical symbol at time t on the blank orbit. -/
def trace (suffix : List Rotor) (t : Nat) : Reading := (orbit (rule suffix) t).observe

def translate (k : Nat) (v : Reading) : Reading := { v with cell := southwest k v.cell }

private theorem translate_zero (v : Reading) : translate 0 v = v := by
  cases v; simp [translate, southwest]

private def Model.observe (m : Model) : Reading := ⟨m.cell, m.heading, m.read⟩

private theorem observe_matches {suffix region k s m} (same : Matches suffix region k s m)
    (inside : region m.cell) (small : m.read < opening.length) :
    s.observe = translate k m.observe := by
  simp [State.observe, translate, Model.observe, same.cell, same.heading, read_eq same inside small]

private theorem initial_trace (suffix : List Rotor) (t : Nat) (ht : t < 73) :
    trace suffix t = (sample t).observe := by
  simpa [trace, translate_zero] using
    observe_matches (from_blank suffix t (by omega)) True.intro (short_reads ⟨t,ht⟩)

/-- Every finite suffix has the same 18-phase block as the empty suffix, with signed
displacement (−1,−1) per copy and equality of the incoming heading and old symbol. -/
theorem blank_highway (suffix : List Rotor) (k j : Nat) (hj : j < 18) :
    trace suffix (55+18*k+j) = translate k (trace [] (55+j)) := by
  rw [initial_trace [] (55+j) (by omega)]
  have same := replay (block_start suffix k) j (fun i hi =>
    ⟨block_inside ⟨i,by omega⟩, short_reads ⟨55+i,by omega⟩⟩)
  exact observe_matches same (block_inside ⟨j,hj⟩) (short_reads ⟨55+j,by omega⟩)

private theorem decompose {t : Nat} (h : 55 ≤ t) :
    ∃ k j : Nat, j < 18 ∧ t = 55+18*k+j := by
  exact ⟨(t-55)/18, (t-55)%18, by omega, by omega⟩

/-- The suffix is invisible to the head even during the transient. -/
theorem same_trace_from_blank (a b : List Rotor) (t : Nat) : trace a t = trace b t := by
  by_cases h : t < 55
  · rw [initial_trace a t (by omega), initial_trace b t (by omega)]
  · obtain ⟨k,j,hj,rfl⟩ := decompose (by omega : 55 ≤ t)
    rw [blank_highway a k j hj, blank_highway b k j hj]

theorem only_first_six_read (suffix : List Rotor) (t : Nat) : (trace suffix t).symbol < 6 := by
  by_cases h : t < 55
  · rw [initial_trace suffix t (by omega)]
    exact short_reads ⟨t,by omega⟩
  · obtain ⟨k,j,hj,rfl⟩ := decompose (by omega : 55 ≤ t)
    rw [blank_highway suffix k j hj, initial_trace [] (55+j) (by omega)]
    exact short_reads ⟨55+j,by omega⟩

private theorem one_period (suffix : List Rotor) {t : Nat} (h : 55 ≤ t) :
    trace suffix (t+18) = translate 1 (trace suffix t) := by
  obtain ⟨k,j,hj,rfl⟩ := decompose h
  rw [show 55+18*k+j+18 = 55+18*(k+1)+j by omega, blank_highway suffix (k+1) j hj,
    blank_highway suffix k j hj]
  simp [translate, southwest]
  congr 2 <;> omega

/-- Step 55 is the first start time for the repeating head/heading/old-symbol trace. -/
theorem exact_trace_onset (suffix : List Rotor) (s : Nat) :
    (∀ t, s ≤ t → trace suffix (t+18) = translate 1 (trace suffix t)) ↔ 55 ≤ s := by
  constructor
  · intro h
    by_cases late : 55 ≤ s
    · exact late
    apply False.elim
    have e := congrArg Reading.symbol (h 54 (by omega))
    rw [initial_trace suffix 54 (by decide), initial_trace suffix (54+18) (by decide)] at e
    exact (by decide : (sample 72).read ≠ (sample 54).read) e
  · intro hs t ht
    exact one_period suffix (by omega)

private theorem initial_cell (suffix : List Rotor) (t : Nat) (ht : t < 73) :
    (trace suffix t).cell = (sample t).cell :=
  congrArg Reading.cell (initial_trace suffix t ht)

private theorem early_path : ∀ i : Fin 17,
    (sample (38+i.val+18)).cell = southwest 1 (sample (38+i.val)).cell := by decide +kernel

/-- Positions alone repeat with the displacement earlier than the old-symbol trace. -/
theorem exact_path_onset (suffix : List Rotor) (s : Nat) :
    (∀ t, s ≤ t → (trace suffix (t+18)).cell = southwest 1 (trace suffix t).cell) ↔ 38 ≤ s := by
  constructor
  · intro h
    by_cases late : 38 ≤ s
    · exact late
    have e := h 37 (by omega)
    rw [initial_trace suffix 37 (by decide), initial_trace suffix (37+18) (by decide)] at e
    exact False.elim ((by decide : (sample 55).cell ≠ southwest 1 (sample 37).cell) e)
  · intro hs t ht
    by_cases full : 55 ≤ t
    · exact congrArg Reading.cell (one_period suffix full)
    let i : Fin 17 := ⟨t-38, by omega⟩
    have eqTime : 38+i.val = t := by dsimp [i]; omega
    have check := early_path i
    rw [eqTime] at check
    rw [initial_cell suffix (t+18) (by omega), initial_cell suffix t (by omega)]
    exact check

/-- Even a period of the x-coordinate with constant integer displacement must be a
multiple of 18. Thus the exhibited positive period is the least for the head path. -/
theorem period_multiple_of_eighteen (suffix : List Rotor) (s p : Nat) (dx : Int)
    (periodic : ∀ t, s ≤ t → (trace suffix (t+p)).cell.1 = (trace suffix t).cell.1 + dx) :
    18 ∣ p := by
  let base := 55+18*s
  have iterate (n : Nat) :
      (trace suffix (base+n*p)).cell.1 = (trace suffix base).cell.1 + (n:Int)*dx := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, periodic _ (by dsimp [base]; omega), ih,
        Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have x (k : Nat) :
      (trace suffix (55+18*k)).cell.1 = (trace [] 55).cell.1 - (k:Int) :=
    congrArg (fun r : Reading => r.cell.1) (blank_highway suffix k 0 (by decide))
  have eqn := iterate 18
  change (trace suffix (55+18*s+18*p)).cell.1 = (trace suffix (55+18*s)).cell.1 + (18:Int)*dx at eqn
  rw [show 55+18*s+18*p=55+18*(s+p) by omega, x, x, Int.natCast_add] at eqn
  exact Nat.dvd_of_mod_eq_zero (by omega)

end TurmiteLean.Highways.LLRLLR
