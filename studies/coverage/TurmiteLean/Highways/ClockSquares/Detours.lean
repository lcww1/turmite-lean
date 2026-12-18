import TurmiteLean.Highways.ClockSquares.Landmarks

namespace TurmiteLean.Highways.ClockSquares
open SquareCircuit SquareAtlas

structure Law where
  start : Nat
  linear : Nat
  quadratic : Nat
  base : Pose
  drift : Cell
  deriving DecidableEq, Repr

def Law.time (s : Law) (n : Nat) := s.start+s.linear*n+s.quadratic*n*n
def Law.pose (s : Law) (n : Nat) := moved s.base (s.drift.1*n,s.drift.2*n)

private def rates (m : Mode) (grow : Bool) : Nat × Nat :=
  match m with
  | .seed => (0,0)
  | .ray true _ => (1,0)
  | .ray false _ => (0,1)
  | .sheet b _ _ => if b==grow then (1,0) else (0,1)

def formula (c : Course) (q : Cursor) (a : Address) : Law :=
  let uv := a.mode.params (q.stage+1) q.copy
  let step := rates a.mode q.growing
  ⟨c.time q.stage+a.fixed+a.growth*q.stage+a.width*q.copy+q.tick,
   c.linear+c.quadratic*q.stage+c.quadratic*q.stage+a.growth+(if q.growing then a.width else 0),c.quadratic,
   moved a.pose (a.mode.delta uv.1 uv.2),a.mode.delta step.1 step.2⟩

def measure (c : Course) (q : Cursor) := (resolve c q).map (formula c q)

private theorem base_ok {c : Course} {q : Cursor} {a : Address} (ok : resolve c q=some a) :
    q.copy<a.mode.copies (q.stage+1) ∧ (!q.growing || isSheet a.mode)=true := by
  unfold resolve at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,by assumption⟩

private theorem params_linear (m : Mode) (q : Cursor) (n : Nat) (base : q.copy<m.copies (q.stage+1))
    (valid : (!q.growing || isSheet m)=true) :
    let left := m.params (q.stage+n+1) (q.index n)
    let right := m.params (q.stage+1) q.copy
    let step := rates m q.growing
    left=(right.1+step.1*n,right.2+step.2*n) := by
  cases m with
  | seed => simp [Mode.copies] at base
  | ray b s => cases b <;> simp [rates,Mode.params]
  | sheet b s t =>
    cases b <;> cases h : q.growing <;>
      simp [Cursor.index,Mode.copies,Mode.params,rates,h] at * <;> omega

private theorem delta_linear (m : Mode) (u v du dv n : Nat) :
    m.delta (u+du*n) (v+dv*n)=((m.delta u v).1+(m.delta du dv).1*n,
      (m.delta u v).2+(m.delta du dv).2*n) := by
  generalize m.axes=axes
  have disp (t : Trend) (a d : Nat) :
      t.disp (a+d*n)=t.disp a+t.disp d*n := by
    cases t <;> simp [Trend.disp,Int.neg_add,Int.neg_mul]
  simp only [Mode.delta,disp]
  apply Prod.ext <;> dsimp only <;> grind

theorem measured {c : Course} {w : Word} (follow : Follows c w) {q : Cursor} {s : Law}
    (ok : measure c q=some s) (n : Nat) :
    (⟨(orbit w (s.time n)).cell,(orbit w (s.time n)).heading⟩ : Pose)=s.pose n := by
  cases h : resolve c q with
  | none => simp [measure,h] at ok
  | some a =>
    simp [measure,h] at ok
    subst s
    obtain ⟨base,valid⟩ := base_ok h
    have pos := at_address follow h n
    dsimp only at pos
    have clock : (formula c q a).time n=
        c.time (q.stage+n)+a.fixed+a.growth*(q.stage+n)+a.width*q.index n+q.tick := by
      cases b : q.growing <;> simp [Law.time,formula,Course.time,Cursor.index,b] <;> grind
    rw [clock]
    rw [params_linear a.mode q n base valid,delta_linear] at pos
    simpa only [Law.pose,formula,moved,Int.add_assoc] using pos

end TurmiteLean.Highways.ClockSquares
