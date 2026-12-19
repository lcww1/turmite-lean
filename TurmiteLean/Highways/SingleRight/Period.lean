import TurmiteLean.Highways.SingleRight.Propagation
import TurmiteLean.Highways.SingleRight.Primitive

/-!
# Least periods for translation of the path

Even a putative period starting arbitrarily late must respect the speed
of the proved drift. With horizontal displacement ±2 there is just one
possible shorter positive lag. With displacement ±1 there is none.
-/

namespace TurmiteLean.Highways.SingleRight

def shift (p delta : Cell) : Cell := (p.1+delta.1,p.2+delta.2)

def PathFrom (X : Nat → State) (start p : Nat) (delta : Cell) : Prop :=
  ∀ i, start ≤ i → (X (i+p)).cell = shift (X i).cell delta

structure Events (X : Nat → State) (p : Nat) (delta : Cell) : Prop where
  path : PathFrom X 0 p delta
  heading : ∀ i, (X (i+p)).heading = (X i).heading
  read : ∀ i, (X (i+p)).read = (X i).read

/-- The least positive lag even for a tail of the position sequence alone. -/
def Least (X : Nat → State) (p : Nat) : Prop :=
  ∀ start q delta, 0 < q → PathFrom X start q delta → p ≤ q

structure Highway (X : Nat → State) (p : Nat) (delta : Cell) : Prop where
  positive : 0 < p
  moving : delta ≠ (0,0)
  events : Events X p delta
  least : Least X p

variable {m p q start : Nat} {s : State} {X : Nat → State} {D E : Cell}
  {d : Split m} {F : Frame}

theorem PathFrom.extend (h : PathFrom X 0 p D) (hp : 0 < p)
    (e : PathFrom X start q E) : PathFrom X 0 q E := by
  have aux (k : Nat) : ∀ i, start ≤ i+k → (X (i+q)).cell = shift (X i).cell E := by
    induction k with
    | zero => exact e
    | succ k ih =>
      intro i hi
      have a := ih (i+p) (by omega)
      rw [show i+p+q = i+q+p by omega, h _ (Nat.zero_le _), h i (Nat.zero_le _)] at a
      simp only [shift, Prod.mk.injEq] at a
      apply Prod.ext <;> simp only [shift] <;> omega
  exact fun i _ => aux start i (by omega)

private theorem repeat_x (h : PathFrom X 0 p D) (k : Nat) :
    (X (k*p)).cell.1 = (X 0).cell.1 + k * D.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, h _ (Nat.zero_le _)]
    simp only [shift, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc]

theorem PathFrom.speed (h : PathFrom X 0 p D) (e : PathFrom X 0 q E) :
    (p : Int) * E.1 = (q : Int) * D.1 := by
  have a := repeat_x h q
  have b := repeat_x e p
  rw [Nat.mul_comm] at a
  omega

theorem small_lag (h : PathFrom X 0 p D) (e : PathFrom X 0 q E)
    (hp : 0 < q) (lt : q < p) (n : Int) (hd : D.1 = n ∨ D.1 = -n)
    (hn : n = 1 ∨ n = 2) : n = 2 ∧ p = q+q := by
  have sp := h.speed e
  obtain ⟨z,hz⟩ : ∃ z : Int, p * z = q * n := by
    rcases hd with hd | hd
    · exact ⟨E.1, by rw [← hd, sp]⟩
    · exact ⟨-E.1, by rw [Int.mul_neg, sp, hd, Int.mul_neg, Int.neg_neg]⟩
  have pos : 0 < (p : Int) := by omega
  have lo : 1 ≤ z := by
    by_cases h0 : z ≤ 0
    · have l := Int.mul_le_mul_of_nonneg_left h0 (Int.le_of_lt pos)
      rcases hn with rfl | rfl <;> omega
    · omega
  have hi : z < n := by
    by_cases h0 : n ≤ z
    · have l := Int.mul_le_mul_of_nonneg_left h0 (Int.le_of_lt pos)
      rcases hn with rfl | rfl <;> omega
    · omega
  have : z = 1 := by omega
  rw [this, show n = 2 by omega, Int.mul_one] at hz
  omega

private theorem direction {a b : Cell} {u v : Side}
    (h : b = shift a E) (g : neighbour b v = shift (neighbour a u) E) : v = u := by
  subst b
  cases u <;> cases v <;> simp [neighbour, shift] at g ⊢ <;> omega

private theorem same_heading (hp : 0 < p) (h : Events (run m s) p D)
    (e : PathFrom (run m s) 0 q E) (i : Nat) :
    (run m s (i+q)).heading = (run m s i).heading := by
  rw [← h.heading (i+q), ← h.heading i, show i+q+p = i+p+q by omega]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i+p ≠ 0 by omega)
  rw [hj, Nat.succ_add]
  exact direction (u := (run m s (j+1)).heading) (v := (run m s (j+q+1)).heading)
    (e j (Nat.zero_le _)) (by
      have g := e (j+1) (Nat.zero_le _)
      rw [Nat.succ_add] at g
      exact g)

private theorem mark_of_heading (m : Nat) (s : State) :
    mark m s = decide ((step (word m) s).heading = Parity.turnRight s.heading) := by
  simp only [mark, step, turn_rule]
  by_cases h : s.read = m <;> cases hh : s.heading <;> simp [h, Parity.turn,
    Parity.turnLeft, Parity.turnRight]

theorem trace_shift (hp : 0 < p) (h : Events (run m s) p D)
    (e : PathFrom (run m s) 0 q E) (k : Nat) :
    trace m (run m s q) k = trace m s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trace, trace, ih, ← run_add, Nat.add_comm q k]
    have hh := same_heading hp h e k
    have hn := same_heading hp h e (k+1)
    rw [Nat.succ_add] at hn
    rw [mark_of_heading, mark_of_heading, hh]
    change (step (word m) (run m s (k+q))).heading =
      (step (word m) (run m s k)).heading at hn
    rw [hn]

/-- In one block the complementary split takes over. In two blocks
the entrance data recur exactly, in the twice-translated frame. -/
theorem double_entry (h : Entry d F s) :
    Entry d F.next.next (run m s (time d + time d.flip)) ∧
    trace m s (time d + time d.flip) = block d ++ block d.flip := by
  obtain ⟨h₁,t₁⟩ := propagate h
  obtain ⟨h₂,t₂⟩ := propagate h₁
  rw [run_add, trace_add, t₁, t₂]
  exact ⟨h₂,rfl⟩

def twice (z : Cell) := shift z z

theorem double_events (h : Entry d F s) :
    Events (run m s) (time d + time d.flip) (twice F.unit) := by
  have hc := (double_entry h).1
  have a := follow_forever h
  have b := follow_forever hc
  constructor
  · intro i _
    rw [Nat.add_comm i, run_add, (b i).1.cell, (a i).1.cell, Frame.advance, Frame.advance]
    change (_,_) = shift _ (shift F.unit F.unit)
    simp [shift, Frame.unit, Frame.next, Int.add_assoc]
  · intro i
    rw [Nat.add_comm i, run_add, (b i).1.heading, (a i).1.heading]
    rfl
  · intro i
    rw [Nat.add_comm i, run_add, (b i).2, (a i).2]

theorem unbalanced (h : Entry d F s) (hne : d ≠ d.flip) :
    Highway (run m s) (time d + time d.flip) (twice F.unit) := by
  have pos : 0 < time d + time d.flip := by rw [time_eq]; omega
  have dx : (twice F.unit).1 = 2 ∨ (twice F.unit).1 = -2 := by
    cases F with | mk base u => cases u <;> first | exact Or.inl rfl | exact Or.inr rfl
  have ev := double_events h
  refine ⟨pos, fun he => by rw [he] at dx; simp at dx, ev, ?_⟩
  intro start q delta hq path
  have eq := ev.path.extend pos path
  by_cases lt : q < time d + time d.flip
  · have pr := (small_lag ev.path eq hq lt 2 dx (.inr rfl)).2
    apply False.elim
    apply hne
    apply (half_iff d).mp
    refine ⟨trace m s q, ?_⟩
    rw [← (double_entry h).2, pr, trace_add, trace_shift pos ev eq]
  · omega

theorem balanced (h : Entry d F s) (he : d = d.flip) :
    Highway (run m s) (time d) F.unit := by
  have h₁ := (propagate h).1
  rw [← he] at h₁
  have a := follow_forever h
  have b := follow_forever h₁
  have ev : Events (run m s) (time d) F.unit := by
    constructor
    · intro i _
      rw [Nat.add_comm i, run_add, (b i).1.cell, (a i).1.cell, Frame.advance]
      rfl
    · intro i
      rw [Nat.add_comm i, run_add, (b i).1.heading, (a i).1.heading]
      rfl
    · intro i
      rw [Nat.add_comm i, run_add, (b i).2, (a i).2]
  have pos : 0 < time d := by rw [time_eq]; omega
  have dx : F.unit.1 = 1 ∨ F.unit.1 = -1 := by
    cases F with | mk base u => cases u <;> first | exact Or.inl rfl | exact Or.inr rfl
  refine ⟨pos, fun e => by rw [e] at dx; simp at dx, ev, ?_⟩
  intro start q delta hq path
  have eq := ev.path.extend pos path
  by_cases lt : q < time d
  · have := (small_lag ev.path eq hq lt 1 dx (.inl rfl)).1
    contradiction
  · omega

end TurmiteLean.Highways.SingleRight
