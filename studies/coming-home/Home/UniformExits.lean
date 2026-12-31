import Paired.Corollaries

/-! Experimental extension of the results at ca35804. Only completed laps are used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical
open HalfLap
variable {p : Trace} {t n m : ℕ} {r s : Cell → Rotor}
def AgreePorts (l : Book) : Prop :=
  ∀ j : ℤ, j % 2 = 1 → l (exitPort j) % 2 = l home % 2

theorem agree_uniform (v : Word) (a : ℕ) : AgreePorts (uniformLabel v a) := by
  intro j hj
  unfold uniformLabel
  split
  · rfl
  · cases letter v (a/2) <;> simp [cornerLabel,home,exitPort] <;> omega

theorem agree_pair {l : Book} (Z : AgreePorts l) (C : Circuit p t n r)
    (D : Circuit p (t+n) m s)
    (onD : ∀ q, OnContour s q → mark l r q % 2 = mark l r home % 2) :
    SamePort p t n m ∧ AgreePorts (mark (mark l r) s) := by
  obtain ⟨j,e,d⟩ := D.midpoint
  have oj := odd_port D ((D.track _ (by omega)).trans e)
  have first : follow r home (n/2) = exitPort j := by
    apply C.only_exit.mp
    have h := onD _ (D.only_exit.mpr e)
    by_contra no
    rw [mark,ind_false no,Nat.add_zero,Z j oj,mark,
        ind_true (show OnContour r home from ⟨0,rfl⟩)] at h
    omega
  obtain ⟨k,b,c⟩ := C.midpoint
  have eq : k = j := congrArg (fun z : Position => z.1.1) (b.symm.trans first)
  subst k
  refine ⟨⟨j,(C.track _ (by omega)).trans first,(D.track _ (by omega)).trans e,c,d⟩,?_⟩
  intro i hi
  have iff : OnContour s (exitPort i) ↔ OnContour r (exitPort i) := by
    rw [D.only_exit,C.only_exit,e,first]
  simp only [mark,ind_congr iff,ind_true (show OnContour r home from ⟨0,rfl⟩),
    ind_true (show OnContour s home from ⟨0,rfl⟩)]
  have := Z i hi
  omega

variable {v : Word} {a k : ℕ}
theorem agree_after (V : Both v) (x : Tape) (ha : a < size v)
    (H : History (poses V a x) (2*k) t) :
    ∃ l : Book, AgreePorts l ∧ IsCertificate v (frame V a x t).opening l := by
  induction k generalizing t with
  | zero =>
    rw [Nat.mul_zero] at H
    cases H
    exact ⟨_,agree_uniform v a,uniform_certificate v a⟩
  | succ k ih =>
    rw [Nat.mul_succ] at H
    cases H with
    | extend H' B =>
      cases H' with
      | extend H'' A =>
        obtain ⟨l,Z,K⟩ := ih H''
        obtain ⟨r,C,_,K'⟩ := lift_lap V x ha A K
        obtain ⟨s,D,Y,K''⟩ := lift_lap V x ha B K'
        exact ⟨_,(agree_pair Z C D Y).2,K''⟩

theorem uniform_physical_pair (V : Both v) (ha : a < size v) (u : ℕ → Ranks v)
    (H : History (actual a u) (2*k) t) (A : Lap (actual a u) t n)
    (B : Lap (actual a u) (t+n) m) :
    SamePort (actual a u) t n m := by
  rw [actual_eq V ha] at H A B ⊢
  let x : Tape := fun i => turnOf (u i)
  obtain ⟨l,Z,K⟩ := agree_after V x ha H
  obtain ⟨r,C,_,K'⟩ := lift_lap V x ha A K
  obtain ⟨s,D,Y,_⟩ := lift_lap V x ha B K'
  exact (agree_pair Z C D Y).1

end
end TurmiteLean.Redraw.Probability.Paired
