import Paired.Trace
/-! The unique exit, the displacement bound and the effect of two
consecutive contour flips on the mirror line. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

open HalfLap
variable {p : Trace} {t n m : ℕ} {r s : Cell → Rotor}

theorem distance (r : Cell → Rotor) (k : ℕ) :
    (follow r home k).1.1.natAbs + (follow r home k).1.2.natAbs ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [follow]
    simp only [next]
    generalize Parity.turn _ _ = d
    cases d <;> simp only [neighbour] <;> omega

theorem Circuit.midpoint (C : Circuit p t n r) :
    ∃ j : ℤ, follow r home (n/2) = exitPort j ∧ 2*(j.natAbs+1) ≤ n := by
  have h := evenLength C.closed C.sym
  have pos := C.closed.positive
  have up := firstHalf C.closed C.sym (j := n/2-1) (by omega)
  have down : (follow r home (n/2)).1.2 < 0 := by
    by_contra! e
    exact (Nat.lt_irrefl _) ((upperIff C.closed C.sym (by omega : n/2 < n)).mp e)
  have step : follow r home (n/2) = next r (follow r home (n/2-1)) := by
    exact congrArg (follow r home) (show n/2 = n/2-1+1 by omega)
  have e : ∃ j, follow r home (n/2) = exitPort j := by
    rw [step] at down ⊢
    simp only [next] at down ⊢
    generalize Parity.turn _ _ = d at down ⊢
    refine ⟨(follow r home (n/2-1)).1.1,?_⟩
    cases d <;> simp [neighbour,exitPort] at down ⊢ <;> omega
  obtain ⟨j,hj⟩ := e
  have d := distance r (n/2)
  rw [hj] at d
  change j.natAbs + 1 ≤ n/2 at d
  exact ⟨j,hj,by omega⟩

theorem Circuit.only_exit (C : Circuit p t n r) {j : ℤ} :
    OnContour r (exitPort j) ↔ follow r home (n/2) = exitPort j := by
  constructor
  · intro onC
    obtain ⟨i,hi,h⟩ := C.closed.index onC
    have fixed : mirrorPosition (follow r home i) = follow r home i := by
      rw [h]
      simp [mirrorPosition,mirror,exitPort,mirrorSide,Side.opposite,neighbour]
    rcases (fixedExactly C.closed C.sym hi).mp fixed with z|z
    · subst i; simp [follow,home,exitPort] at h
    · exact z ▸ h
  · exact fun e => ⟨_,e⟩

theorem Circuit.length_le (C : Circuit p t n r) {q : Trace} {u : ℕ}
    (D : Circuit q u m s) (sub : ∀ z, OnContour s z → OnContour r z) : m ≤ n := by
  have map (i : Fin m) : ∃ j : Fin n, follow r home j.val = follow s home i.val := by
    obtain ⟨j,hj,e⟩ := C.closed.index (sub _ ⟨i.val,rfl⟩)
    exact ⟨⟨j,hj⟩,e⟩
  choose f hf using map
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    apply D.closed.distinct i.isLt j.isLt
    rw [← hf, ← hf,e]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Just the home bit and all downward port bits have to be unmarked. -/
def Clear (l : Book) := l home % 2 = 0 ∧ ∀ j, l (exitPort j) % 2 = 0

def SamePort (p : Trace) (t n m : ℕ) : Prop :=
  ∃ j : ℤ, p (t+n/2) = exitPort j ∧ p (t+n+m/2) = exitPort j ∧
    2*(j.natAbs+1) ≤ n ∧ 2*(j.natAbs+1) ≤ m

theorem pair_flips {l : Book} (Z : Clear l) (C : Circuit p t n r)
    (D : Circuit p (t+n) m s)
    (onD : ∀ q, OnContour s q → mark l r q % 2 = mark l r home % 2) :
    SamePort p t n m ∧ Clear (mark (mark l r) s) := by
  have base : mark l r home % 2 = 1 := by
    have := Z.1
    rw [mark,ind_true (show OnContour r home from ⟨0,rfl⟩)]
    omega
  obtain ⟨j,e,d⟩ := D.midpoint
  have first : follow r home (n/2) = exitPort j := by
    apply C.only_exit.mp
    have a := (onD _ (D.only_exit.mpr e)).trans base
    by_contra no
    rw [mark,ind_false no,Nat.add_zero,Z.2] at a
    contradiction
  obtain ⟨k,b,c⟩ := C.midpoint
  have eq : k = j := congrArg (fun z : Position => z.1.1) (b.symm.trans first)
  subst k
  refine ⟨⟨j,(C.track _ (by omega)).trans first,(D.track _ (by omega)).trans e,c,d⟩,?_,?_⟩
  · rw [mark,ind_true (show OnContour s home from ⟨0,rfl⟩)]
    omega
  · intro i
    have iff : OnContour s (exitPort i) ↔ OnContour r (exitPort i) := by
      rw [D.only_exit,C.only_exit,e,first]
    simp only [mark,ind_congr iff]
    have := Z.2 i
    omega

variable {v : Word} {a : ℕ} (V : Both v) (x : Tape)

theorem zero_key (free : tag v a = none) :
    IsCertificate v (frame V a x 0).opening (fun _ => 0) := by
  apply even_certificate
  intro c
  change a%2 = 0
  simpa [tag] using free

/-- Arbitrary pairs can leave marks elsewhere. At the very first return,
all marks belong to the first contour. Every side of lap two lies on it. -/
theorem first_two (ha : a < size v) (free : tag v a = none)
    (A : Lap (poses V a x) 0 n) (B : Lap (poses V a x) n m) :
    SamePort (poses V a x) 0 n m ∧ m ≤ n ∧
    ∀ i, i < m → ∃ j, j < n ∧ poses V a x (n+i) = poses V a x j := by
  obtain ⟨r,C,_,K⟩ := lift_lap V x ha A (zero_key V x free)
  rw [Nat.zero_add] at K
  obtain ⟨s,D,H,_⟩ := lift_lap V x ha B K
  have sub : ∀ z, OnContour s z → OnContour r z := by
    intro z h
    have e := H z h
    by_contra no
    simp [mark,ind_false no,ind_true (show OnContour r home from ⟨0,rfl⟩)] at e
  have port : SamePort (poses V a x) 0 n m := by
    have D' : Circuit (poses V a x) (0+n) m s := by simpa using D
    exact (pair_flips (l := fun _ => 0) ⟨rfl,fun _ => rfl⟩ C D' H).1
  refine ⟨port,C.length_le D sub,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := C.closed.index (sub _ ⟨i,rfl⟩)
  have q := C.track j hj.le
  rw [Nat.zero_add] at q
  exact ⟨j,hj,(D.track _ hi.le).trans (q.trans e).symm⟩

end
end TurmiteLean.Redraw.Probability.Paired
