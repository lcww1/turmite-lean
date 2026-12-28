import Family
import PowersAll

namespace TurmiteLean.Highways.Delayed
open Memory

/-- The face on the left of an L-first walk or on the right of its reflection.
Coordinates for this test are the auxiliary east/south face coordinates. -/
def homeTicks (b : Bool) (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 => homeTicks b w t +
      if Ant.nw (back b 0 (pos w blank t)) (compass b (dir w blank t)) = (0,0) then 1 else 0

namespace Code
variable (x : Code) (b : Bool)

theorem initial_trajectory (t : Nat) :
    walk (x.word b) blank t = x.decode b 0 (@Ant.run x.clock t) := by
  induction t with
  | zero =>
    rw [← show encode b 0 blank = @Ant.run x.clock 0 by cases b <;> rfl]
    exact (x.initial b 0 blank (valid_blank _)).symm
  | succ t ih => rw [walk, ih]; exact x.one_step b 0 _

theorem home_eq (t : Nat) : homeTicks b (x.word b) t = @Ant.home x.clock t := by
  let _ : Ant.Clock := x.clock
  have inverse (d : Ant.Dir) : compass b (side b d) = d := by cases b <;> cases d <;> rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    change homeTicks b (x.word b) (t+1) =
      @Ant.home x.clock t + if @Ant.face x.clock t = (0,0) then 1 else 0
    rw [homeTicks, ih]
    simp only [pos, dir, initial_trajectory, decode, bf, inverse, Ant.face]
    split <;> simp_all only [↓reduceIte]

theorem blank_home (t : Nat) : t ≤ 50 * (homeTicks b (x.word b) t + 3) := by
  rw [home_eq]
  exact @Ant.homeBound x.clock t

/-- Explicit uniform upper bound for the blank start only. -/
theorem blank_upper (T : Nat) (h : 1 ≤ T) :
    radius (x.word b) blank T ≤ 35*T.log2 + 36 := by
  let _ : Ant.Clock := x.clock
  have m : radius (x.word b) blank T ≤ Ant.record T := by
    refine Finset.sup_le fun t ht => ?_
    have hi := Ant.inside (t := t) (T := T) (by simpa [Nat.lt_succ_iff] using ht)
    rw [show pos (x.word b) blank t = front b 0 (Ant.run t).p by
      unfold pos; rw [initial_trajectory]; rfl, isometry]
    have e : back b 0 blank.cell = (0,0) := by cases b <;> rfl
    rw [e]
    simpa [WordAnt.distInf, Ant.norm] using hi
  suffices Ant.record T ≤ 35*T.log2 + 36 from m.trans this
  have block (n k : Nat) (le : 35*k ≤ n) : 49^n * 2^k ≤ 50^n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add,Nat.pow_add 50,Nat.mul_right_comm,Nat.pow_mul,Nat.pow_mul 50,
      ← Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  by_contra bad
  have u := block (Ant.record T-2) (T.log2+1) (by omega)
  have j := Nat.le_of_mul_le_mul_left (Nat.le_trans u (Ant.upper T h)) (Nat.pow_pos (by decide))
  exact Nat.not_le_of_lt Nat.lt_log2_self j

/-- A repeated word is given its full alphabet, including arbitrary paint
in the extra phases. No assumption about projection of that paint is needed. -/
theorem power_start (n : Nat) (hn : 0 < n) (s : State)
    (v : Valid (Short.power (x.word b) n hn) s) (p : Painted s) :
    Growth (Short.power (x.word b) n hn) s := by
  rw [← x.power_eq b n hn] at v ⊢
  exact (x.repeatCode n hn).growth b v p

end Code

/-- The originally proposed finite-paint pilot. -/
theorem five_left (w : Word)
    (h : w.turns = [.left,.left,.left,.left,.left,.right,.right])
    (s : State) (v : Valid w s) (p : Painted s) : Growth w s :=
  finite_start true 2 [] 0 w h s v p

end TurmiteLean.Highways.Delayed
