import Redraw.Law
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.Highways TurmiteLean.EvenDilation

noncomputable section

instance : MeasurableSpace Rotor := ⊤
instance : DiscreteMeasurableSpace Rotor := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : Countable Rotor := Function.Injective.countable
  (f := fun r : Rotor => r == .right) (by intro a b; cases a <;> cases b <;> decide)
instance : MeasurableSpace Side := ⊤
instance : DiscreteMeasurableSpace Side := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Each occurrence is a ticket, even when two values coincide. -/
def tickets (l : List Rotor) : Measure Rotor :=
  (l.map Measure.dirac).sum

theorem tickets_apply (l : List Rotor) (r : Rotor) :
    tickets l {r} = (l.count r : ℝ≥0∞) := by
  induction l with
  | nil => simp [tickets]
  | cons a t ih =>
    change tickets t {r} = _ at ih
    rw [show tickets (a :: t) = Measure.dirac a + tickets t by simp [tickets]]
    by_cases e : a = r <;> simp [Measure.add_apply, ih, e, add_comm]

theorem tickets_all (l : List Rotor) : tickets l univ = l.length := by
  induction l with
  | nil => simp [tickets]
  | cons a t ih =>
    rw [show tickets (a :: t) = Measure.dirac a + tickets t by simp [tickets]]
    simp [Measure.add_apply, ih, add_comm]

def mass (v : Word) : Measure Rotor :=
  (v.turns.length : ℝ≥0∞)⁻¹ • tickets v.turns

theorem pos (v : Word) : (v.turns.length : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (List.length_pos_iff.mpr v.nonempty).ne'

instance (v : Word) : IsProbabilityMeasure (mass v) := by
  constructor
  rw [mass, Measure.smul_apply, tickets_all, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_self (pos v) (ENNReal.natCast_ne_top _)

theorem mass_single (v : Word) (r : Rotor) :
    mass v {r} = (v.turns.count r : ℝ≥0∞) / v.turns.length := by
  rw [mass, Measure.smul_apply, tickets_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

theorem mass_pos {v : Word} (V : Both v) (r : Rotor) : 0 < mass v {r} := by
  obtain ⟨i, hi⟩ := V r
  simp only [letter, List.getElem?_eq_getElem i.isLt, Option.getD_some] at hi
  have m : r ∈ v.turns := hi ▸ List.getElem_mem i.isLt
  rw [mass_single]
  exact ENNReal.div_pos (by exact_mod_cast (List.count_pos_iff.mpr m).ne')
    (ENNReal.natCast_ne_top _)

theorem equal_mass_iff {v w : Word} : mass v = mass w ↔ EqualBias v w := by
  have one (r : Rotor) : mass v {r} = mass w {r} ↔
      w.turns.length * v.turns.count r = v.turns.length * w.turns.count r := by
    rw [mass_single, mass_single,
      ENNReal.div_eq_div_iff (pos w) (ENNReal.natCast_ne_top _) (pos v) (ENNReal.natCast_ne_top _)]
    norm_cast
  constructor
  · exact fun h => (one .right).mp (by rw [h])
  · intro h
    apply Measure.ext_of_singleton
    intro r
    apply (one r).mpr
    have z := List.perm_iff_count.mp (wheel_perm h) r
    simpa only [wheel, count_wheel] using z

def iid (v : Word) := Measure.infinitePi (fun _ : ℕ => mass v)
instance (v : Word) : IsProbabilityMeasure (iid v) := by unfold iid; infer_instance

/-- The observable on infinite tapes. -/
def poses {v : Word} (V : Both v) (a : ℕ) (x : ℕ → Rotor) (n : ℕ) : Position :=
  (walk (fun i => byTurn V (x i)) a n).1.pos

theorem prefix_eq {v : Word} {x y : ℕ → Draw v} {a n : ℕ}
    (h : ∀ k, k < n → x k = y k) : walk x a n = walk y a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih fun k hk => h k (by omega)
    have d := h (walk y a n).2 (Nat.lt_succ_of_le (used_le y a n))
    simp only [walk, e, d]

theorem poses_measurable {v : Word} (V : Both v) (a : ℕ) : Measurable (poses V a) := by
  apply Measurable.of_eval
  intro n
  let trunc := fun (x : ℕ → Rotor) (i : Fin n) => x i
  let ext := fun (x : Fin n → Rotor) (i : ℕ) => if h : i < n then x ⟨i,h⟩ else Rotor.left
  have ht : Measurable trunc := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have he : Measurable (fun x => poses V a (ext x) n) := measurable_of_countable _
  have eq : (fun x => poses V a x n) = (fun x => poses V a (ext x) n) ∘ trunc := by
    funext x
    simp only [Function.comp_apply, poses]
    rw [prefix_eq (x := fun i => byTurn V (x i)) (y := fun i => byTurn V (ext (trunc x) i))
      (a := a) (n := n) (by intro i hi; simp [ext,trunc,hi])]
  rw [eq]
  exact he.comp ht

def law {v : Word} (V : Both v) (a : ℕ) := (iid v).map (poses V a)
instance {v : Word} (V : Both v) (a : ℕ) : IsProbabilityMeasure (law V a) :=
  (Measure.isProbabilityMeasure_map_iff (poses_measurable V a).aemeasurable).mpr inferInstance

theorem forward {v w : Word} (V : Both v) (W : Both w) {a b : ℕ}
    (ha : a < size v) (hb : b < size w) (init : tag v a = tag w b) (bias : EqualBias v w) :
    law V a = law W b := by
  have same : poses V a = poses W b := by
    funext x n
    exact (coupled ha hb init (D := fun i => byTurn V (x i)) (E := fun i => byTurn W (x i))
      (fun i => byTurn_match V W (x i)) n).1.pos
  unfold law iid
  rw [same, equal_mass_iff.mpr bias]

def index : Rotor → Fin shortPairs.turns.length
  | .left => ⟨1, by decide⟩
  | .right => ⟨0, by decide⟩

def startIndex : Option Rotor → ℕ
  | none => 0
  | some .right => 1
  | some .left => 3

def canon (x : ℕ → Rotor) (s : Option Rotor) (n : ℕ) :=
  (walk (fun k => slot shortPairs (index (x k))) (startIndex s) n).1.pos

theorem reduce {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) (x : ℕ → Rotor) (n : ℕ) :
    poses V a x n = canon x (tag v a) n := by
  have sub (s : Option Rotor) : startIndex s < size shortPairs ∧
      s = tag shortPairs (startIndex s) := by
    cases s with
    | none => decide
    | some r => cases r <;> decide
  apply (coupled ha (sub (tag v a)).1 (sub (tag v a)).2
    (D := fun i => byTurn V (x i)) (E := fun i => slot shortPairs (index (x i)))
    (fun k => slot_match ((V (x k)).choose_spec.trans (by
      have h (r : Rotor) : r = letter shortPairs (index r).val := by cases r <;> decide
      exact h _))) n).1.pos

def signal (p : Position) : Rotor := if p.2 = .east then .right else .left


theorem first (x : ℕ → Rotor) (s : Option Rotor) :
    signal (canon x s 1) = s.getD (x 0) := by
  let y := fun _ : ℕ => x 0
  have h : canon x s 1 = canon y s 1 := by
    unfold canon
    rw [prefix_eq (x := fun k => slot shortPairs (index (x k)))
        (y := fun k => slot shortPairs (index (y k))) (n := 1) (a := startIndex s)
        (by intro k hk; have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk); subst k; rfl)]
  rw [h]
  unfold y
  cases x 0 <;> cases s with
  | none => decide
  | some r => cases r <;> decide

/-- Check the first four moves in a two-pair representative, then the first
free pick. Later draws are irrelevant. -/
def tiny (r s t : Rotor) : ℕ → Rotor
  | 0 => r
  | 1 => s
  | _ => t

theorem cnt_mono {v : Word} (D : ℕ → Draw v) (a : ℕ) :
    Monotone (fun n => (walk D a n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [walk]
  split <;> omega

theorem consumed {v : Word} (x y : ℕ → Draw v) (a n : ℕ)
    (h : ∀ k, k ≤ (walk y a n).2 → x k = y k) : walk x a (n+1) = walk y a (n+1) := by
  have z : walk x a n = walk y a n := by
    suffices ∀ m, m ≤ n → walk x a m = walk y a m from this n le_rfl
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro hm
      have le : m ≤ n := by omega
      simp only [walk, ih le,h _ (cnt_mono y a le)]
  simp only [walk,z,h _ le_rfl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem test_lap (r u v w : Rotor) :
    let D := fun i => slot shortPairs (index (tiny u v w i))
    (walk D (startIndex (some r)) 4).2 = 2 ∧
      (walk D (startIndex (some r)) 4).1.pos = home ∧
      signal (canon (tiny u v w) (some r) 5) = w := by
  cases r <;> cases u <;> cases v <;> cases w <;> decide +kernel

theorem fifth (x : ℕ → Rotor) (r : Rotor) :
    signal (canon x (some r) 5) = x 2 := by
  let y := tiny (x 0) (x 1) (x 2)
  have h := test_lap r (x 0) (x 1) (x 2)
  have z : canon x (some r) 5 = canon y (some r) 5 := by
    unfold canon
    rw [consumed (fun i => slot shortPairs (index (x i))) (fun i => slot shortPairs (index (y i)))
      (startIndex (some r)) 4 (by
        intro k hk
        rw [show (walk (fun i => slot shortPairs (index (y i))) (startIndex (some r)) 4).2 = 2
          from h.1] at hk
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> rfl)]
  rw [z]
  exact h.2.2

def atStep (n : ℕ) (p : ℕ → Position) := signal (p n)

theorem signal_measurable (n : ℕ) : Measurable (atStep n) := by
  have h : Measurable (fun s : Side => if s = .east then Rotor.right else Rotor.left) :=
    .of_discrete
  exact h.comp (measurable_snd.comp (measurable_pi_apply n))

theorem observe_first {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) :
    (law V a).map (atStep 1) = (tag v a).elim (mass v) Measure.dirac := by
  rw [law, Measure.map_map (signal_measurable _) (poses_measurable _ _)]
  have h : atStep 1 ∘ poses V a = fun x => (tag v a).getD (x 0) := by
    funext x
    simp only [Function.comp_apply, atStep, reduce V ha, first]
  rw [h]
  cases tag v a with
  | none => exact Measure.infinitePi_map_eval (fun _ : ℕ => mass v) 0
  | some r =>
    change (iid v).map (fun _ => r) = Measure.dirac r
    simp

theorem observe_fifth {v : Word} (V : Both v) {a : ℕ} (ha : a < size v)
    {r : Rotor} (hr : tag v a = some r) : (law V a).map (atStep 5) = mass v := by
  rw [law, Measure.map_map (signal_measurable _) (poses_measurable _ _)]
  have h : atStep 5 ∘ poses V a = fun x => x 2 := by
    funext x
    simp only [Function.comp_apply, atStep, reduce V ha, hr, fifth]
  rw [h]
  exact Measure.infinitePi_map_eval (fun _ : ℕ => mass v) 2

theorem no_atom_law {v : Word} (V : Both v) (r : Rotor) : mass v ≠ Measure.dirac r := by
  intro h
  cases r with
  | left => have p := mass_pos V .right; simp [h] at p
  | right => have p := mass_pos V .left; simp [h] at p

/-- Two one-time marginals suffice for the classification. -/
theorem inverse {v w : Word} (V : Both v) (W : Both w) {a b : ℕ}
    (ha : a < size v) (hb : b < size w)
    (o : (law V a).map (atStep 1) = (law W b).map (atStep 1))
    (l : (law V a).map (atStep 5) = (law W b).map (atStep 5)) :
    tag v a = tag w b ∧ EqualBias v w := by
  rw [observe_first V ha, observe_first W hb] at o
  cases s : tag v a <;> cases t : tag w b <;> rw [s, t] at o
  · exact ⟨rfl, equal_mass_iff.mp o⟩
  · exact (no_atom_law V _ o).elim
  · exact (no_atom_law W _ o.symm).elim
  · rename_i r u
    rw [observe_fifth V ha s, observe_fifth W hb t] at l
    refine ⟨?_, equal_mass_iff.mp l⟩
    change Measure.dirac r = Measure.dirac u at o
    have z := congrArg (fun μ : Measure Rotor => μ {r}) o
    by_contra e
    have ne : u ≠ r := fun g => e (congrArg some g.symm)
    simp [ne] at z

/-- Equality as measures on the entire sequence of poses. -/
theorem classification {v w : Word} (V : Both v) (W : Both w) {a b : ℕ}
    (ha : a < size v) (hb : b < size w) :
    law V a = law W b ↔ tag v a = tag w b ∧ EqualBias v w :=
  ⟨fun h => inverse V W ha hb (by rw [h]) (by rw [h]),
   fun h => forward V W ha hb h.1 h.2⟩

end
end TurmiteLean.Redraw.Probability
