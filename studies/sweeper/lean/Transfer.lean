import Coupling
namespace Sweeper.Memory

abbrev board := Int → Int → Nat
abbrev W := (initQ 2 107).g
def ip := (runP I prepared).p
def bp := (mirror (runLR E blankLR)).p
def Entry := entrance (runLR E blankLR)
abbrev B := window (-1870) (-1077) bp
abbrev A := window (-321) (-121) ip

theorem fields {p : board} {ox oy : Int} (g : Good ox oy W p)
    (a b : Int) (ha : a ≤ 47) : p (ox+a) (oy+b) = (cell? W a b).getD 0 := by
  by_cases hl : a < -3
  · rw [cell?_none_of_col_neg _ _ _ (by omega)]
    exact g.2.1 _ _ (by omega)
  by_cases ht : b < 0
  · rw [cell?_none_of_row_neg _ _ _ ht]
    exact g.2.2 _ _ (by omega) (.inl (by omega))
  by_cases hb : (W.length:Int) ≤ b
  · rw [cell?_none_of_row_ge _ _ _ (by omega)]
    exact g.2.2 _ _ (by omega) (.inr (by omega))
  obtain ⟨c,e⟩ := cover a b (by omega) ha (by omega) (show b < (W.length:Int) by omega)
  exact (g.1 a b c e).trans (by rw [e]; rfl)

theorem poseI (s : PSt) (x : s.x = -321) (y : s.y = -101) (h : s.h = 3) :
    s = window (-321) (-121) s.p := by
  cases s
  simp only at x y h
  subst_vars
  rfl

theorem ideal : runP I prepared = A ∧ Good (-321) (-121) W ip := by
  have f := forever 107 0 0 0 (-14) _ (by decide)
    (good_ideal (initial0 0).g 0 (-14))
  have eq : tsum 0 0 107 = I := by
    rw [stepTime 106 0 0 (by decide), stepTime 105 0 0 (by decide),
        show (105:Nat) = 3*35 by rfl, triple_time 35 0]
    rfl
  have el : asum 0 107 = 107 := by
    change 2+(0+asum 2 105) = 107
    have go (k : Nat) : asum 2 (3*k) = 3*k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 3*(k+1) = 3*k+1+1+1 by omega,asum,asum,asum]
        change 1+(2+(0+asum 2 (3*k))) = _
        omega
    rw [show (105:Nat) = 3*35 by rfl,go]
  have base : (⟨idealPlane (initial0 0).g 0 (-14),0+(initQ 0 0).x,
      -14+(initQ 0 0).y,(initQ 0 0).h⟩ : PSt) = prepared := rfl
  simp only [base,eq,el] at f
  have b : (runP I prepared).x = -321 ∧ (runP I prepared).y = -101 ∧
      (runP I prepared).h = 3 ∧ Good (-321) (-121) W (runP I prepared).p := f
  exact ⟨poseI _ b.1 b.2.1 b.2.2.1, b.2.2.2⟩

theorem blank (e : Entry) : mirror (runLR E blankLR) = B ∧ Good (-1870) (-1077) W bp := by
  have x := e.1
  have y := e.2.1
  have h := e.2.2.1
  refine ⟨?_,e.2.2.2⟩
  unfold B window bp start2 mirror
  simp only [x,y,h]
  rfl

theorem lr_add (a b : Nat) (z : PSt) : runLR (a+b) z = runLR b (runLR a z) := by
  induction a generalizing z with
  | zero => simp [runLR]
  | succ a ih => rw [Nat.succ_add, runLR, ih, runLR]

theorem blank_tail (e : Entry) (t : Nat) :
    mirror (runLR (E+t) blankLR) = runP t B := by
  rw [lr_add,mirrored_run t _ (by rw [e.2.2.1]; decide), (blank e).1]

theorem ideal_tail (t : Nat) : runP (I+t) prepared = runP t A := by
  rw [runP_add,ideal.1]

structure Match (a b : PSt) : Prop where
  x : b.x = a.x - 1549
  y : b.y = a.y - 956
  h : b.h = a.h
  fields : ∀ x y, x ≤ -274 → b.p (x-1549) (y-956) = a.p x y

theorem common (u v : board) (l : Good (-321) (-121) W u) (r : Good (-1870) (-1077) W v) :
    Match (window (-321) (-121) u) (window (-1870) (-1077) v) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro x y hx
  have a := fields l (x+321) (y+121) (by omega)
  have b := fields r (x+321) (y+121) (by omega)
  rw [show (-321:Int)+(x+321)=x by omega, show (-121:Int)+(y+121)=y by omega] at a
  rw [show (-1870:Int)+(x+321)=x-1549 by omega, show (-1077:Int)+(y+121)=y-956 by omega] at b
  exact b.trans a.symm

theorem advance {a b : PSt} (rel : Match a b) (bound : a.x ≤ -274) :
    Match (stepP a) (stepP b) := by
  have same := rel.fields a.x a.y bound
  have r : b.p b.x b.y = a.p a.x a.y := by rw [rel.x,rel.y];exact same
  constructor
  · simp only [stepP,r,rel.h]; have := rel.x; omega
  · simp only [stepP,r,rel.h]; have := rel.y; omega
  · simp only [stepP,r,rel.h]
  · intro x y hx
    have u : (x-1549=b.x ∧ y-956=b.y) ↔ (x=a.x ∧ y=a.y) := by
      rw [rel.x,rel.y];omega
    simp only [stepP,r,u,rel.fields _ _ hx]

theorem agreement (e : Entry) (t : Nat) : Match (runP t A) (runP t B) := by
  induction t with
  | zero => exact common _ _ ideal.2 (blank e).2
  | succ t ih =>
    rw [runP_add,runP_add]
    exact advance ih (half ideal.2 t)

theorem future (e : Entry) (t : Nat) :
    Match (runP (I+t) prepared) (mirror (runLR (E+t) blankLR)) := by
  rw [ideal_tail,blank_tail e]
  exact agreement e t
end Sweeper.Memory
#print axioms Sweeper.Memory.future
