import Estimate
import Syntax

/-! Project full visit counts to the literal length for the lower bound.
The delayed dynamics only constrain the upper bound. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Delayed.Code
open Filter Asymptotics

variable (x : Code)
instance positiveLength (x : Code) : NeZero x.data.length := ⟨x.positive.ne'⟩

def turns : WordAnt.Word x.data.length :=
  fun i => if atOrZero x.data i.val < 3 then .R else .L

theorem mixed : WordAnt.Mixed x.turns := by
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp x.three
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp x.zero
  exact ⟨⟨⟨i,hi⟩, by simp [turns, atOrZero, hi, ei]⟩,
         ⟨⟨j,hj⟩, by simp [turns, atOrZero, hj, ej]⟩⟩

def heading : Ant.Dir → WordAnt.Dir
  | .N => .N | .E => .E | .S => .S | .W => .W

def project (s : Ant.World) : WordAnt.State x.data.length :=
  ⟨s.p, heading s.d, fun p => ⟨s.v p % x.data.length, Nat.mod_lt _ x.positive⟩⟩

theorem project_step (s : Ant.World) :
    x.project (@Ant.step x.clock s) = WordAnt.step x.turns (x.project s) := by
  let _ : Ant.Clock := x.clock
  have turn : WordAnt.turn (x.turns ((x.project s).phase s.p)) (heading s.d) =
      heading (Ant.out s) := by
    change WordAnt.turn (if x.tag (s.v s.p) < 3 then .R else .L) _ =
      heading (if x.tag (s.v s.p) < 3 then Ant.right s.d else Ant.left s.d)
    split <;> cases s.d <;> rfl
  have move : WordAnt.ahead s.p (heading (Ant.out s)) = Ant.go s.p (Ant.out s) := by
    cases (Ant.out s) <;> rfl
  have turn' := turn
  simp only [project] at turn'
  simp only [project, Ant.step, WordAnt.step, turn', move]
  congr 1
  funext p
  by_cases e : p = s.p
  · subst p
    rw [Function.update_self]
    apply Fin.ext
    simp only [ite_true, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
  · simp [e]

theorem project_walk (s : Ant.World) (t : ℕ) :
    WordAnt.run x.turns (x.project s) t = x.project (@Window.walk x.clock s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [WordAnt.run, ih]; exact (x.project_step _).symm

theorem lower (s : Ant.World) (a : ℝ)
    (ha : a < 1 / (2 * Real.log (WordAnt.lam x.turns))) :
    ∀ᶠ t : ℕ in atTop, a * Real.log t ≤ @Window.farthest x.clock s t := by
  have e : WordAnt.MInf x.turns (x.project s) = @Window.farthest x.clock s := by
    funext t
    unfold WordAnt.MInf Window.farthest
    congr 1
    funext j
    rw [project_walk]
    rfl
  rw [← e]
  exact WordAnt.eventually_MInf x.mixed (x.project s) a ha

theorem tendsto_log : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The upper estimate allows a seed-dependent constant. The lower
coefficient depends only on the turn frequencies in the literal word. -/
theorem order (s : Ant.World) (h : @Window.Ready x.clock s) :
    (fun T : ℕ => (@Window.farthest x.clock s T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T := by
  let _ : Ant.Clock := x.clock
  constructor
  · obtain ⟨C, hC⟩ := Window.upper h
    refine IsBigO.of_bound (1 / Real.log (50 / 49) + |C|) ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_log.eventually_ge_atTop 1] with T hT hl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    have := hC T hT
    have a := le_abs_self C
    have b := abs_nonneg C
    have e : (1 / Real.log (50 / 49) + |C|) * Real.log T =
        Real.log T / Real.log (50 / 49) + |C| * Real.log T := by ring
    rw [e]
    nlinarith
  · let L := Real.log (WordAnt.lam x.turns)
    have l : 0 < L := Real.log_pos (WordAnt.one_lt_lam x.mixed)
    have c : 1 / (4 * L) < 1 / (2 * L) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine IsBigO.of_bound (4 * L) ?_
    filter_upwards [x.lower s _ c, tendsto_log.eventually_ge_atTop 0] with T hT hl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hl]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hT
    linarith

end TurmiteLean.Highways.Delayed.Code
