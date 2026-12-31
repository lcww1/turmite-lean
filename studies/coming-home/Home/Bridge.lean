import Home.Kernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

open HalfLap Paired
variable {v : Word} {L : ℕ} {r : Tiles} {σ : Cell → ℕ}
def records (v : Word) (σ : Cell → ℕ) (x : Mask) :=
  ∀ c b, (c,b) ∈ x ↔ 0 ≤ c.2 ∧ tag v (σ c) = some b

theorem upper_count (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    (c : Cell) (top : 0 ≤ c.2) :
    EvenDilation.visits r (L/2) c = passes r c := by
  suffices ∀ i, L/2 ≤ i → i ≤ L →
      EvenDilation.visits r (L/2) c = EvenDilation.visits r i c by
    rw [this L (by omega) le_rfl,C.visits_full]
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ i h ih =>
    intro le
    have ne : c ≠ (follow r home i).1 := by
      intro e
      rw [e] at top
      have := (upperIff C sym (by omega : i < L)).mp top
      omega
    rw [C.visits_succ (by omega),ite_eq_right ne,Nat.add_zero,ih (by omega)]

/-- The parity mask is computed by the same upper walk used in the kernel. -/
theorem arc_counts (C : Closed r L) (sym : ∀ x, r (mirror x) = r x) :
    ∃ z, Walk r home z ∧ ∀ c b, (c,b) ∈ z ↔
      0 ≤ c.2 ∧ b = r c ∧ passes r c % 2 = 1 := by
  have pos := C.positive
  have go (i : ℕ) (le : i ≤ L/2) : ∃ z, Walk r (follow r home i) z ∧
      ∀ c b, (c,b) ∈ z ↔ 0 ≤ c.2 ∧ b = r c ∧
        EvenDilation.visits r i c % 2 ≠ passes r c % 2 := by
    induction le using Nat.decreasingInduction with
    | self =>
      have endpt : (follow r home (L/2)).1.2 < 0 := by
        by_contra! h
        exact lt_irrefl _ ((upperIff C sym (by omega : L/2 < L)).mp h)
      refine ⟨_,.stop endpt,?_⟩
      intro c b
      by_cases e : 0 ≤ c.2
      · simp [upper_count C sym c e]
      · simp [e]
    | of_succ i hi ih =>
      obtain ⟨z,w,d⟩ := ih
      have up := firstHalf C sym (j := i) (by omega)
      refine ⟨_,Walk.step (p := follow r home i) up w,?_⟩
      intro c b
      rw [Finset.mem_symmDiff,d,C.visits_succ (by omega),Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      by_cases e : c = (follow r home i).1
      · subst c
        by_cases t : b = r (follow r home i).1 <;> simp [t,up]
        omega
      · simp [e]
  obtain ⟨z,w,d⟩ := go 0 (by omega)
  refine ⟨z,w,?_⟩
  intro c b
  rw [d,visits_zero]
  simp only [Nat.zero_mod]
  have eq : (0 ≠ passes r c % 2) ↔ passes r c % 2 = 1 := by omega
  rw [eq]

theorem board_update {x : Mask} (A : Admissible v σ) (X : records v σ x)
    (C : Closed (letters v σ) L) (sym : ∀ c, letters v σ (mirror c) = letters v σ c) :
    ∃ y, records v (after v σ) y ∧ letters v σ ∈ event x y := by
  obtain ⟨z,w,d⟩ := arc_counts C sym
  have fitsx : letters v σ ∈ fits x := by
    rintro ⟨c,b⟩ hb
    have e := ((X c b).mp hb).2
    unfold tag at e
    split at e
    · contradiction
    · exact Option.some.inj e
  refine ⟨x ∆ z,?_,fitsx,by rw [change];exact w⟩
  intro c b
  rw [Finset.mem_symmDiff,X,d]
  by_cases h : 0 ≤ c.2
  · obtain ⟨l,K⟩ := A.certified
    have le := passes_le_two (letters v σ) c
    have ev := even_of_two_passes K c
    have t := tag_after (v := v) (a := σ c) (A.valid c) le ev
    unfold after
    change _ ↔ _ ∧ tag v ((σ c + passes (letters v σ) c) % size v) = _
    rw [t]
    generalize passes (letters v σ) c = k at *
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl|rfl|rfl <;> by_cases par : σ c % 2 = 0 <;>
      simp [h,par,tag,letters,eq_comm]
    omega
  · simp [h]

variable {a t n : ℕ} (V : Both v) (x : Tape)

theorem prefix_tags (ha : a < size v)
    (no : ∀ i, 0 < i → i ≤ n → poses V a x (t+i) ≠ home) (c : Cell) :
    tag v ((frame V a x (t+n)).opening c) = tag v ((frame V a x t).opening c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have G : Good v (frame V a x (t+n)) := walk_good _ ha _
    rw [← Nat.add_assoc,no_reset V a x (t+n) (no (n+1) (by omega) le_rfl)]
    exact (prepare_tags G _ _).trans (ih (fun i hi h => no i hi (by omega)))

/-- Retain the final revised board of the published lift_lap proof long
enough to identify its mask. This follows Paired.Trace at ca35804. -/
theorem lap_transition {X : Mask} (ha : a < size v)
    (A : Lap (poses V a x) t n) (recX : records v (frame V a x t).opening X) :
    ∃ y, records v (frame V a x (t+n)).opening y ∧ kernel v X y ≠ 0 := by
  have G0 : Good v (frame V a x t) := walk_good _ ha _
  obtain ⟨l,K⟩ := G0.ok.certified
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

    have recU : records v u.opening X := by
      intro c b
      have e : tag v (u.opening c) = tag v ((frame V a x t).opening c) :=
        (prepare_tags G d c).trans (prefix_tags V x ha (t := t) (n := n)
          (fun i hi le => A.first i hi (by omega)) c)
      rw [recX c b,e]
    obtain ⟨y,hY,ef⟩ := board_update U.ok recU C (fun c => by simp [letters,U.sym c])
    rw [eq]
    exact ⟨y,hY,possible V ef.1 ef.2⟩

end
end TurmiteLean.Redraw.Probability.Home
