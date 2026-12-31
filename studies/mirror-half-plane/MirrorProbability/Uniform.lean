import MirrorProbability.PathLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.Highways TurmiteLean.EvenDilation
noncomputable section

def raw {α : Type} [MeasurableSpace α] (l : List α) : Measure α := (l.map Measure.dirac).sum

theorem raw_total {α : Type} [MeasurableSpace α] (l : List α) : raw l univ = l.length := by
  induction l with
  | nil => simp [raw]
  | cons a t ih =>
    rw [show raw (a :: t) = Measure.dirac a + raw t by simp [raw]]
    simp [Measure.add_apply, ih, add_comm]

theorem raw_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (l : List α) {f : α → β} (hf : Measurable f) :
    (raw l).map f = raw (l.map f) := by
  induction l with
  | nil => simp [raw]
  | cons a l ih =>
    rw [show raw (a :: l) = Measure.dirac a + raw l by simp [raw],
      Measure.map_add _ _ hf, Measure.map_dirac' hf, ih]
    simp [raw]

theorem raw_single (l : List ℕ) (r : ℕ) : raw l {r} = (l.count r : ℝ≥0∞) := by
  induction l with
  | nil => simp [raw]
  | cons a t ih =>
    rw [show raw (a :: t) = Measure.dirac a + raw t by simp [raw]]
    by_cases e : a = r <;> simp [Measure.add_apply, ih, e, add_comm]

def uniform (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • raw (List.finRange n)

theorem uniform_prob (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform, Measure.smul_apply, raw_total, List.length_finRange, smul_eq_mul, mul_comm,
    ← div_eq_mul_inv]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

theorem uniform_get (l : List ℕ) :
    (uniform l.length).map l.get = (l.length : ℝ≥0∞)⁻¹ • raw l := by
  rw [uniform, Measure.map_smul, raw_map _ Measurable.of_discrete, List.map_get_finRange]
  exact Measurable.of_discrete.aemeasurable

/-- One bin of indices for each flag class, in aligned coordinates. -/
def bin (v : Word) : Option Rotor → List ℕ
  | none => (List.range v.turns.length).map (fun k => 2*k)
  | some r => (List.range (size v)).filter (fun i => decide (tag v i = some r))

theorem bin_spec (v : Word) (c : Option Rotor) (i : ℕ) :
    i ∈ bin v c ↔ i < size v ∧ tag v i = c := by
  cases c with
  | some r => simp [bin]
  | none =>
    simp only [bin, List.mem_map, List.mem_range, size, tag]
    by_cases h : i % 2 = 0
    · simp only [ite_eq_left h, and_true]
      constructor
      · rintro ⟨k,hk,hki⟩; omega
      · intro hi; exact ⟨i/2,by omega,by omega⟩
    · simp only [ite_eq_right h, reduceCtorEq, and_false, iff_false]
      rintro ⟨k,_,eq⟩; omega

theorem bin_nodup (v : Word) (c : Option Rotor) : (bin v c).Nodup := by
  cases c with
  | none => exact List.nodup_range.map (by intro a b e; simp only at e; omega)
  | some r => exact List.nodup_range.filter _

theorem bin_pos {v : Word} (V : Both v) (c : Option Rotor) : 0 < (bin v c).length := by
  apply List.length_pos_iff.mpr
  obtain ⟨i,hi⟩ : ∃ i, i < size v ∧ tag v i = c := by
    cases c with
    | none => exact ⟨0,size_pos v,rfl⟩
    | some r =>
      obtain ⟨k,hk⟩ := V r
      exact ⟨2*k.val+1,by unfold size; omega, by
        simp [tag, show (2*k.val+1)/2 = k.val by omega,hk]⟩
  have m := (bin_spec v c i).mpr hi
  intro e
  simp [e] at m

/-- Pick one rank per class. Only the rank for the queried class is used. -/
abbrev Ranks (v : Word) := (c : Option Rotor) → Fin (bin v c).length
def pick {v : Word} (u : Ranks v) (c : Option Rotor) := (bin v c).get (u c)
def draw {v : Word} (u : Ranks v) : Draw v where
  pick i := pick u (tag v i)
  valid _i _ := ((bin_spec v _ _).mp (List.get_mem _ _)).1
  keep _i _ := ((bin_spec v _ _).mp (List.get_mem _ _)).2

def ranks {v : Word} (V : Both v) : Measure (Ranks v) :=
  let _ : ∀ c, IsProbabilityMeasure (uniform (bin v c).length) :=
    fun c => uniform_prob _ (bin_pos V c)
  Measure.infinitePi (fun c => uniform (bin v c).length)

instance ranks_prob {v : Word} (V : Both v) : IsProbabilityMeasure (ranks V) := by
  let _ : ∀ c, IsProbabilityMeasure (uniform (bin v c).length) :=
    fun c => uniform_prob _ (bin_pos V c)
  unfold ranks
  infer_instance

theorem pick_map {v : Word} (V : Both v) (c : Option Rotor) :
    (ranks V).map (fun u => pick u c) = ((bin v c).length : ℝ≥0∞)⁻¹ • raw (bin v c) := by
  let _ : ∀ c, IsProbabilityMeasure (uniform (bin v c).length) :=
    fun c => uniform_prob _ (bin_pos V c)
  have h := Measure.infinitePi_map_eval (fun c => uniform (bin v c).length) c
  change (ranks V).map ((bin v c).get ∘ (fun u => u c)) = _
  have he : Measurable (fun u : Ranks v => u c) := measurable_pi_apply c
  rw [← Measure.map_map (Measurable.of_discrete (f := (bin v c).get)) he]
  change (ranks V).map (fun u => u c) = _ at h
  rw [h, uniform_get]

theorem uniform_class {v : Word} (V : Both v) {i j : ℕ} (_hi : i < size v)
    (hj : j < size v) (e : tag v j = tag v i) :
    ((ranks V).map fun u => (draw u).pick i) {j} =
    ((bin v (tag v i)).length : ℝ≥0∞)⁻¹ := by
  change ((ranks V).map fun u => pick u (tag v i)) {j} = _
  rw [pick_map, Measure.smul_apply, raw_single, List.count_eq_one_of_mem (bin_nodup _ _)
    ((bin_spec v _ _).mpr ⟨hj,e⟩)]
  simp

def turnOf {v : Word} (u : Ranks v) : Rotor := letter v (pick u none / 2)

theorem turn_meas {v : Word} : Measurable (turnOf (v := v)) :=
  (Measurable.of_discrete (f := fun i : Fin (bin v none).length =>
    letter v ((bin v none).get i / 2))).comp (measurable_pi_apply none)

theorem free_turn {v : Word} (V : Both v) : (ranks V).map turnOf = mass v := by
  let f := fun i : ℕ => letter v (i/2)
  have e : (bin v none).map f = v.turns := by
    apply List.ext_getElem
    · simp [bin]
    · intro i hi hj
      simp [bin,f,letter,List.getElem?_eq_getElem hj]
  have p : Measurable (fun u : Ranks v => pick u none) :=
    (Measurable.of_discrete (f := (bin v none).get)).comp (measurable_pi_apply none)
  change (ranks V).map (f ∘ fun u => pick u none) = _
  rw [← Measure.map_map (measurable_of_countable f) p, pick_map, Measure.map_smul,
    raw_map _ (measurable_of_countable f),e]
  simp [mass,bin,tickets,raw]
  exact (measurable_of_countable f).aemeasurable

def actual {v : Word} (a : ℕ) (u : ℕ → Ranks v) (n : ℕ) :=
  (walk (fun k => draw (u k)) a n).1.pos

theorem actual_eq {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) :
    actual (v := v) a = poses V a ∘ (fun u k => turnOf (u k)) := by
  funext u n
  apply (coupled ha ha rfl (D := fun k => draw (u k))
    (E := fun k => byTurn V (turnOf (u k))) (fun k => ?_) n).1.pos
  intro i j _ _ hi hj
  simp only [byTurn, slot, draw, tag, ite_eq_left hi, ite_eq_left hj,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact (V _).choose_spec.symm

def physicalLaw {v : Word} (V : Both v) (a : ℕ) :=
  (Measure.infinitePi (fun _ : ℕ => ranks V)).map (actual (v := v) a)

theorem physical_eq {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) :
    physicalLaw V a = law V a := by
  have ht : Measurable (fun u : ℕ → Ranks v => fun k => turnOf (u k)) :=
    Measurable.of_eval (fun k => turn_meas.comp (measurable_pi_apply k))
  rw [physicalLaw,actual_eq V ha,← Measure.map_map (poses_measurable V a) ht,
    Measure.infinitePi_map_pi _ (f := fun _ => turnOf) (fun _ => turn_meas)]
  simp only [free_turn V,law,iid]

theorem physical_classification {v w : Word} (V : Both v) (W : Both w) {a b : ℕ}
    (ha : a < size v) (hb : b < size w) :
    physicalLaw V a = physicalLaw W b ↔ tag v a = tag w b ∧ EqualBias v w := by
  rw [physical_eq V ha,physical_eq W hb,classification V W ha hb]
end
end TurmiteLean.Redraw.Probability
