import TurmiteLean.Highways.PrefixCertificate

/-!
# Kernel replay of longer atlas transients

Five bits hold the departure count at a site of the finite replay window.
The replay checks every write is inside the window and fits in five bits.
Reads outside the window are zero. The soundness theorem transfers the
result to the original history model on the unbounded lattice.
-/

namespace TurmiteLean.Highways.PackedReplay
open PrefixCertificate

private abbrev Inside (c : Cell) : Prop :=
  -32 ≤ c.1 ∧ c.1 < 32 ∧ -32 ≤ c.2 ∧ c.2 < 32

private def index (c : Cell) : Nat := (c.1+32).toNat + 64*(c.2+32).toNat

private theorem index_injective {c v : Cell} (hc : Inside c) (hv : Inside v)
    (h : index c = index v) : c = v := by
  obtain ⟨cx,cy⟩ := c
  obtain ⟨vx,vy⟩ := v
  simp only [Inside, index] at *
  apply Prod.ext <;> dsimp <;> omega

private def digit (n i : Nat) : Nat := (n >>> (5*i)) % 2^5

private def replaceDigit (n i v : Nat) : Nat :=
  n ^^^ ((digit n i ^^^ v) <<< (5*i))

private theorem digit_bit (n i k : Nat) :
    (digit n i).testBit k = (decide (k < 5) && n.testBit (5*i+k)) := by
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem digit_replace (n i j v : Nat) (small : v < 2^5) :
    digit (replaceDigit n i v) j = if j = i then v else digit n j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases same : j = i
  · subst j
    simp only [ite_true, digit_bit, replaceDigit, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hk : k < 5
    · simp [hk]
    · simp [hk, Nat.testBit_lt_two_pow (show v < 2^k from
        Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))]
  · simp only [ite_eq_right same, digit_bit,
      replaceDigit, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hk : k < 5
    · by_cases lo : 5*j+k < 5*i
      · simp [hk, show ¬5*j+k ≥ 5*i by omega]
      · have up : 5 ≤ 5*j+k-5*i := by omega
        have bound := Nat.pow_le_pow_right (by decide : 0 < 2) up
        simp [hk, show ¬5*j+k-5*i < 5 by omega,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small bound)]
    · simp [hk]

private def count (n : Nat) (c : Cell) : Nat := if Inside c then digit n (index c) else 0

private theorem count_replace (n : Nat) (c v : Cell) (x : Nat)
    (inside : Inside c) (small : x < 2^5) :
    count (replaceDigit n (index c) x) v = if c = v then x else count n v := by
  by_cases h : c = v
  · subst v; simp [count, inside, digit_replace, small]
  · by_cases hv : Inside v
    · have idx : index v ≠ index c := fun e => h (index_injective hv inside e).symm
      simp [count, h, digit_replace, small, idx]
    · simp [count, h, hv]

private structure Snapshot where
  cell : Cell
  heading : Side
  board : Nat
  peak : Nat
  history : List Cell
  /-- Bit zero records whether the most recent step went east. -/
  east : Nat
  valid : Bool

private def initial : Snapshot := ⟨(0,0), .north, 0, 0, [], 0, true⟩

private def advance (w : Word) (s : Snapshot) : Snapshot :=
  let i := index s.cell
  let old := digit s.board i
  let h := Parity.turn (w.turns[old]?.getD .left) s.heading
  ⟨neighbour s.cell h, h, replaceDigit s.board i (old+1), max s.peak (old+1),
    s.cell :: s.history, 2*s.east + (if h = .east then 1 else 0),
    s.valid && decide (Inside s.cell ∧ old+1 < 2^5)⟩

private def run (w : Word) : Nat → Snapshot
  | 0 => initial
  | t+1 => advance w (run w t)

private structure Represents (s : Snapshot) (m : Model) : Prop where
  cell : s.cell = m.cell
  heading : s.heading = m.heading
  peak : s.peak = m.peak
  history : s.history = m.history
  counts : ∀ c, count s.board c = m.count c

private theorem run_valid_prev (w : Word) (t : Nat) (h : (run w (t+1)).valid = true) :
    (run w t).valid = true := (Bool.and_eq_true_iff.mp h).1

private theorem run_valid_le (w : Word) {t n : Nat} (h : t ≤ n) (hn : (run w n).valid = true) :
    (run w t).valid = true := by
  induction n with
  | zero => simpa [show t = 0 by omega] using hn
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · simpa [eq] using hn
    · exact ih (by omega) (run_valid_prev _ _ hn)

private theorem represents_run (w : Word) (t : Nat) (ok : (run w t).valid = true) :
    Represents (run w t) (sample w t) := by
  induction t with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,fun c => ?_⟩
    simp [run, initial, count, digit, sample, Model.count]
  | succ t ih =>
    let s := run w t
    let m := sample w t
    have prev : Represents s m := ih (run_valid_prev w t ok)
    have guard : Inside s.cell ∧ digit s.board (index s.cell)+1 < 2^5 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    have old : digit s.board (index s.cell) = m.read := by
      calc
        _ = count s.board s.cell := by simp [count, guard.1]
        _ = m.count s.cell := prev.counts _
        _ = m.read := by rw [prev.cell, Model.read]
    change Represents (advance w s) (m.next w)
    refine ⟨?_, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [advance, Model.next, old]
      rw [prev.cell, prev.heading]
    · simp only [advance, Model.next, old, prev.heading]
    · simp only [advance, Model.next, old, prev.peak]
    · simp only [advance, Model.next, prev.cell, prev.history]
    · change count (replaceDigit s.board (index s.cell) _) c = _
      rw [count_replace _ _ _ _ guard.1 guard.2, old, prev.cell, prev.counts]
      by_cases eq : m.cell = c <;> simp [Model.next, Model.read, Model.count, eq]

/-- Beyond any edge in the direction of travel, both packed count fields are forever zero. -/
private abbrev Past (d c : Cell) : Prop :=
  (0 < d.1 ∧ 32 ≤ c.1) ∨ (d.1 < 0 ∧ c.1 < -32) ∨
  (0 < d.2 ∧ 32 ≤ c.2) ∨ (d.2 < 0 ∧ c.2 < -32)

private theorem past_outside {d c : Cell} (h : Past d c) : ¬ Inside c := by
  unfold Past at h; unfold Inside; omega

private theorem past_next {d c : Cell} (h : Past d c) : Past d (shift d 1 c) := by
  simp only [Past, shift, Int.ofNat_one, Int.one_mul] at *
  rcases h with ⟨dir,edge⟩ | ⟨dir,edge⟩ | ⟨dir,edge⟩ | ⟨dir,edge⟩
  · exact Or.inl ⟨dir,by omega⟩
  · exact Or.inr (Or.inl ⟨dir,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨dir,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨dir,by omega⟩))

private def ray (d : Cell) (before after : Nat) : Nat → Cell → Bool
  | 0, c => decide (Past d c)
  | n+1, c => if Past d c then true else
      let v := shift d 1 c
      count before c == count after v && ray d before after n v

private theorem ray_sound (d : Cell) (before after n : Nat) (c : Cell)
    (h : ray d before after n c = true) (k : Nat) :
    count after (shift d 1 (shift d k c)) = count before (shift d k c) := by
  have past_all {v : Cell} (hp : Past d v) (i : Nat) : Past d (shift d i v) := by
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      have step := past_next ih
      simpa [shift, Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm] using step
  induction n generalizing c k with
  | zero =>
    have outside := past_all (of_decide_eq_true h) k
    simp [count, past_outside outside, past_outside (past_next outside)]
  | succ n ih =>
    by_cases stop : Past d c
    · have outside := past_all stop k
      simp [count, past_outside outside, past_outside (past_next outside)]
    · simp only [ray, ite_eq_right stop, Bool.and_eq_true_iff, beq_iff_eq] at h
      cases k with
      | zero => simpa using h.1.symm
      | succ k =>
        have sh : shift d (k+1) c = shift d k (shift d 1 c) := by
          apply Prod.ext <;> simp [shift, Int.add_mul] <;> omega
        simpa only [sh] using ih _ h.2 k

private def checkReset (a : Pattern) (before after : Snapshot) : Bool :=
  ((after.history.take a.period).eraseDups).all (ray a.drift before.board after.board 64)

/-- The finite conditions, computed with the exact packed board. -/
def accepts (a : Pattern) : Bool :=
  let before := run a.opening a.start
  let after := run a.opening (a.start+a.period)
  after.valid && decide (0 < a.period ∧ a.drift ≠ (0,0) ∧ after.peak ≤ a.opening.turns.length ∧
    after.cell = shift a.drift 1 before.cell ∧ after.heading = before.heading) &&
    checkReset a before after

theorem checked {a : Pattern} (h : accepts a = true) : Checked a := by
  let before := run a.opening a.start
  let after := run a.opening (a.start+a.period)
  obtain ⟨⟨valid, facts⟩, reset⟩ := (show (after.valid = true ∧ decide _ = true) ∧
      checkReset a before after = true from by simpa only [accepts, Bool.and_eq_true_iff] using h)
  obtain ⟨hp,hd,bound,hc,hh⟩ := of_decide_eq_true facts
  have post : Represents after _ := represents_run _ _ valid
  have pre : Represents before _ := represents_run _ _ (run_valid_le _ (Nat.le_add_right _ _) valid)
  apply checked_of_ray_reset a hp hd (post.peak ▸ bound)
  · rwa [← post.cell, ← pre.cell]
  · rwa [← post.heading, ← pre.heading]
  · intro b hb k
    have mem : b ∈ (after.history.take a.period).eraseDups :=
      List.mem_eraseDups.mpr (post.history.symm ▸ hb)
    exact (post.counts _).symm.trans ((ray_sound _ _ _ _ _ (List.all_eq_true.mp reset _ mem) k).trans
      (pre.counts _))

private def eastAt (bits period phase : Nat) : Bool := bits.testBit (period-1-phase)

private def distinctRotations (p bits : Nat) : Prop :=
  ∀ r : Fin p, r.val ≠ 0 → ∃ j : Fin p,
    eastAt bits p j.val ≠ eastAt bits p ((j.val+r.val)%p)

/-- Move the high and low parts of the last period's east-step bits around the cycle. -/
private def rotated (bits p r : Nat) : Nat :=
  let block := bits % 2^p
  ((block <<< r) ||| (block >>> (p-r))) % 2^p

private theorem rotated_bit (bits p r j : Nat) (hr : r < p) (hj : j < p) :
    (rotated bits p r).testBit (p-1-j) = eastAt bits p ((j+r)%p) := by
  simp only [rotated, eastAt, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases wrap : j+r < p
  · simp [Nat.mod_eq_of_lt wrap, show p-1-j < p by omega, show r ≤ p-1-j by omega,
      show p-1-(j+r) < p by omega, show ¬p-r+(p-1-j) < p by omega,
      show p-1-j-r = p-1-(j+r) by omega]
  · have eq : (j+r)%p = j+r-p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [eq, show p-1-j < p by omega, show ¬r ≤ p-1-j by omega,
      show p-1-(j+r-p) < p by omega, show p-r+(p-1-j) = p-1-(j+r-p) by omega]

private def rotationsDiffer (p bits : Nat) : Bool :=
  (List.range p).all fun r => r == 0 || rotated bits p r != bits % 2^p

private theorem rotations_sound {p bits : Nat} (h : rotationsDiffer p bits = true) :
    distinctRotations p bits := by
  intro r hr
  have differs := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at differs
  apply Decidable.byContradiction
  intro none
  apply differs.resolve_left hr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < p
  · let j : Fin p := ⟨p-1-i,by omega⟩
    have ij : p-1-j.val = i := by dsimp [j]; omega
    have equal : eastAt bits p j.val = eastAt bits p ((j.val+r.val)%p) :=
      Decidable.byContradiction fun neq => none ⟨j,neq⟩
    rw [← ij, rotated_bit _ _ _ _ r.isLt j.isLt, ← equal, Nat.testBit_mod_two_pow]
    simp [eastAt, ij, hi]
  · simp only [rotated, Nat.testBit_mod_two_pow, decide_eq_false hi, Bool.false_and]

/-- East steps alone distinguish all rotations for the atlas instances. -/
def primitive (a : Pattern) : Bool :=
  rotationsDiffer a.period (run a.opening (a.start+a.period)).east

private theorem east_bit (w : Word) (t k : Nat) (h : k ≤ t)
    (ok : (run w (t+1)).valid = true) :
    (run w (t+1)).east.testBit (t-k) = decide ((sample w (k+1)).heading = .east) := by
  induction t with
  | zero =>
    have eq : k = 0 := by omega
    subst k
    rw [← (represents_run w 1 ok).heading]
    change (2*0 + (if (run w 1).heading = Side.east then 1 else 0)).testBit 0 = _
    split <;> simp_all
  | succ t ih =>
    let s := run w (t+1)
    let dir := (advance w s).heading
    let b : Nat := if dir = .east then 1 else 0
    have lt : b < 2^1 := by dsimp [b]; split <;> decide
    change (2^1 * s.east + b).testBit (t+1-k) = _
    rw [Nat.testBit_two_pow_mul_add _ lt]
    by_cases last : k = t+1
    · subst k
      simp only [Nat.sub_self, Nat.zero_lt_one, ↓reduceIte]
      have eq : dir = (sample w (t+1+1)).heading := (represents_run _ _ ok).heading
      dsimp [b]; rw [eq]
      split <;> simp_all
    · have hk : k ≤ t := by omega
      simpa [show ¬t+1-k < 1 by omega, show t+1-k-1 = t-k by omega, s] using
        ih hk (run_valid_prev _ _ ok)

theorem primitiveX {a : Pattern} (ok : accepts a = true) (h : primitive a = true) : PrimitiveX a := by
  have valid : (run a.opening (a.start+a.period)).valid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have bit (j : Fin a.period) :
      eastAt (run a.opening (a.start+a.period)).east a.period j.val = decide (phaseMove a j.val = 1) := by
    have hp := j.isLt
    have n : a.start+a.period = (a.start+a.period-1)+1 := by omega
    have hb := east_bit a.opening (a.start+a.period-1) (a.start+j.val) (by omega) (n ▸ valid)
    rw [← n, show a.start+a.period-1-(a.start+j.val) = a.period-1-j.val by omega] at hb
    rw [eastAt, hb]
    unfold phaseMove xMove
    simp only [sample, Model.next, Model.observe]
    exact (fun (d : Side) => show decide (d = .east) = decide ((neighbour (0,0) d).1 = 1) from
      by cases d <;> decide) _
  intro r hr
  obtain ⟨j, diff⟩ := rotations_sound h r hr
  let q : Fin a.period := ⟨(j.val+r.val)%a.period,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  refine ⟨j, fun eq => diff ?_⟩
  exact (bit j).trans ((congrArg (fun x : Int => decide (x = 1)) eq).trans (bit q).symm)

end TurmiteLean.Highways.PackedReplay
