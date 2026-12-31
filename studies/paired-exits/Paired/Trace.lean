import MirrorProbability
import Corner.HalfLap

/-! Lifting a certificate across a completed lap of the lazy redraw.
At a partial time we use the opening revised so far. At the last move we
use the final revision, which explains the entire observed lap. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

/-- Consecutive home times, with no omitted return. -/
structure Lap (p : Trace) (t n : ℕ) : Prop where
  start : p t = home
  pos : 0 < n
  back : p (t+n) = home
  first : ∀ i, 0 < i → i < n → p (t+i) ≠ home

theorem Lap.unique {p : Trace} {t n m : ℕ} (A : Lap p t n) (B : Lap p t m) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (B.first n A.pos h A.back).elim
  · exact h
  · exact (A.first m B.pos h B.back).elim

theorem next_lap {p : Trace} (R : Recurrent p) {t : ℕ} (h : p t = home) :
    ∃ n, Lap p t n := by
  have e := R t h
  exact ⟨Nat.find e,h,(Nat.find_spec e).1,(Nat.find_spec e).2,
    fun i a b c => Nat.find_min e b ⟨a,c⟩⟩

variable {v : Word} {a t n : ℕ} {l : Position → ℕ}

theorem prepare_tags {s : Frame} (G : Good v s) (d : Draw v) (x : Cell) :
    tag v ((prepare d s).opening x) = tag v (s.opening x) := by
  unfold prepare
  split
  · simp only [patch]
    split
    · rename_i h
      rw [d.keep _ (G.ok.valid _)]
      rcases h with h|h <;> rw [h]
      rw [G.sym]
    · rfl
  · rfl

/-- The actual poses since departure and the hit counters agree with the
current revised opening. The labels are the very same ones as at departure. -/
structure Prefix (v : Word) (p : Trace) (t j : ℕ) (l : Position → ℕ) (s : Frame) : Prop where
  key : IsCertificate v s.opening l
  lt : j < period (letters v s.opening)
  track : ∀ i, i ≤ j → p (t+i) = follow (letters v s.opening) home i
  hits : s.hits = visits (letters v s.opening) j

theorem revise {s : Frame} {p : Trace} (G : Good v s) (d : Draw v)
    (H : Prefix v p t n l s) : Prefix v p t n l (prepare d s) := by
  have D := (prepare_good G d).ok.closed
  have E (i : ℕ) (hi : i ≤ n) :
      i < period (letters v (prepare d s).opening) ∧
      follow (letters v (prepare d s).opening) home i = follow (letters v s.opening) home i ∧
      visits (letters v (prepare d s).opening) i = visits (letters v s.opening) i := by
    apply extend_trace G.ok.closed D (lt_of_le_of_lt hi H.lt)
    intro x hx
    have hv : s.hits x ≠ 0 := by
      rw [H.hits]
      have := visits_mono (letters v s.opening) hi x
      omega
    unfold prepare
    split
    · rename_i f
      have no : ¬ pairAt s.pos.1 x := by
        rintro (rfl|rfl)
        · exact hv f.1
        · exact hv f.2
      simp only [letters,patch,ite_eq_right no]
    · rfl
  have same : (prepare d s).hits = s.hits := by unfold prepare; split <;> rfl
  exact ⟨keep_certificate H.key (prepare_tags G d),(E n le_rfl).1,
    fun i hi => (H.track i hi).trans (E i hi).2.1.symm,
    same.trans (H.hits.trans (E n le_rfl).2.2.symm)⟩

abbrev Book := Position → ℕ
def mark (l : Book) (r : Cell → Rotor) : Book := fun p => l p + ind (OnContour r p)

structure Circuit (p : Trace) (t n : ℕ) (r : Cell → Rotor) : Prop where
  closed : Closed r n
  sym : ∀ x, r (mirror x) = r x
  track : ∀ i, i ≤ n → p (t+i) = follow r home i

variable (V : Both v) (x : Tape)

theorem prefix_at (ha : a < size v) (start : poses V a x t = home)
    (K : IsCertificate v (frame V a x t).opening l)
    (no : ∀ i, 0 < i → i ≤ n → poses V a x (t+i) ≠ home) :
    Prefix v (poses V a x) t n l (frame V a x (t+n)) := by
  induction n with
  | zero =>
    have G : Good v (frame V a x t) := walk_good _ ha t
    refine ⟨K,G.ok.closed.positive,?_,?_⟩
    · intro i hi
      rw [show i = 0 by omega];exact start
    · rw [Nat.add_zero,home_reset G start]
      exact funext (fun c => (visits_zero _ c).symm)
  | succ n ih =>
    let s := frame V a x (t+n)
    let d := byTurn V (x (count V a x (t+n)))
    let u := prepare d s
    have G : Good v s := walk_good _ ha _
    have B := revise G d (ih fun i hi le => no i hi (by omega))
    have eq : (frame V a x (t+(n+1))) = moved v u :=
      no_reset V a x (t+n) (no (n+1) (by omega) le_rfl)
    have pp : u.pos = s.pos := by unfold u prepare; split <;> rfl
    have C := (prepare_good G d).ok.closed
    have pre : u.pos = follow (letters v u.opening) home n := pp.trans (B.track n le_rfl)
    have last : poses V a x (t+(n+1)) = follow (letters v u.opening) home (n+1) := by
      change (frame V a x (t+(n+1))).pos = _
      rw [eq,moved_pos (prepare_good G d),pre,follow]
    have le : n < period (letters v u.opening) := B.lt
    have ne : n+1 ≠ period (letters v u.opening) := by
      intro e
      apply no (n+1) (by omega) le_rfl
      exact last.trans (e.symm ▸ C.back : follow (letters v u.opening) home (n+1) = home)
    rw [eq]
    refine ⟨B.key,show n+1 < period (letters v u.opening) by omega,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact last
      · exact B.track i (by omega)
    · funext c
      change u.hits c + (if c = u.pos.1 then 1 else 0) = visits (letters v u.opening) (n+1) c
      rw [C.visits_succ le,pre,B.hits]

/-- Complete the last redraw before the final step, then apply the certificate
update on that finite symmetric board. -/
theorem lift_lap (ha : a < size v) (A : Lap (poses V a x) t n)
    (K : IsCertificate v (frame V a x t).opening l) :
    ∃ r, Circuit (poses V a x) t n r ∧
      (∀ q, OnContour r q → l q % 2 = l home % 2) ∧
      IsCertificate v (frame V a x (t+n)).opening (mark l r) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ A.pos).elim
  | succ n =>
    let s := frame V a x (t+n)
    let d := byTurn V (x (count V a x (t+n)))
    let u := prepare d s
    let r := letters v u.opening
    have G : Good v s := walk_good _ ha _
    have U : Good v u := prepare_good G d
    have B : Prefix v (poses V a x) t n l u :=
      revise G d (prefix_at V x ha A.start K fun i hi le => A.first i hi (by omega))
    have pp : u.pos = s.pos := by unfold u prepare; split <;> rfl
    have pre : u.pos = follow r home n := pp.trans (B.track n le_rfl)
    have head : (moved v u).pos = follow r home (n+1) := by
      rw [moved_pos U,pre,follow]
    have back : (moved v u).pos = home := by
      have h : (finish v (moved v u)).pos = home := A.back
      unfold finish at h
      split at h <;> assumption
    have C : Closed r (period r) := U.ok.closed
    have le : n < period r := B.lt
    have len : n+1 = period r := by
      by_contra ne
      exact C.least (n+1) (by omega) (by omega) (head.symm.trans back)
    have eq : (frame V a x (t+(n+1))).opening = after v u.opening := by
      change (finish v (moved v u)).opening = _
      rw [finish,ite_eq_left back]
      funext c
      change (u.opening c + (u.hits c + if c = u.pos.1 then 1 else 0)) % size v = _
      have e := C.visits_succ le c
      rw [len,C.visits_full] at e
      rw [pre,B.hits]
      change (u.opening c + (visits r n c + if c = (follow r home n).1 then 1 else 0)) % size v = _
      rw [← e];rfl
    refine ⟨r,⟨len.symm ▸ C,?_,?_⟩,fun _ h => B.key.on_contour h,?_⟩
    · intro c; simp only [r,letters,U.sym c]
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact A.back.trans (back.symm.trans head)
      · exact B.track i (by omega)
    · rw [eq]
      exact certificate_after B.key U.ok.valid C

end
end TurmiteLean.Redraw.Probability.Paired
