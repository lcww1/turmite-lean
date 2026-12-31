import MirrorProbability.Reset
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

abbrev Trace := ℕ → Position
def drop (t : ℕ) (p : Trace) (i : ℕ) := p (t+i)
def landing (t : ℕ) : Set Trace :=
  Avoid t ∩ {p | p (t+1) = home}

/-- Gap m n says the (m+1)-st lap starts, and lasts longer than n.
t+1 is the least strictly positive return, not an arbitrary subsequence. -/
def Gap : ℕ → ℕ → Set Trace
  | 0,n => Avoid n
  | m+1,n => ⋃ t, landing t ∩ drop (t+1) ⁻¹' Gap m n

theorem gap_meas (m n : ℕ) : MeasurableSet (Gap m n) := by
  induction m with
  | zero => exact avoid_meas n
  | succ m ih =>
    rw [Gap]
    apply MeasurableSet.iUnion
    intro t
    have ml : MeasurableSet (landing t) := (avoid_meas t).inter
      ((measurable_pi_apply (X := fun _ : ℕ => Position) (t+1)) (measurableSet_singleton home))
    have md : Measurable (drop (t+1)) := Measurable.of_eval (fun i => measurable_pi_apply _)
    exact ml.inter (md ih)

def duration (m : ℕ) (p : Trace) : ℝ≥0∞ :=
  ∑' n, (Gap m n).indicator (fun _ => (1:ℝ≥0∞)) p

theorem expectation (μ : Measure Trace) (m : ℕ) :
    ∫⁻ p, duration m p ∂μ = ∑' n, μ (Gap m n) := by
  unfold duration
  rw [lintegral_tsum (fun n => (measurable_const.indicator (gap_meas m n)).aemeasurable)]
  simp [lintegral_indicator, gap_meas]

theorem two_first (p : Trace) (h : ∀ i, i ≤ 8 → p i = circuit (i%4)) :
    p ∈ landing 3 ∧ drop 4 p ∈ landing 3 := by
  have e (i : ℕ) (hi : 0 < i) (l : i ≤ 3) : circuit (i%4) ≠ home := by
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  refine ⟨⟨?_,h 4 (by decide)⟩,?_,h 8 (by decide)⟩
  · intro i hi l;rw [h i (by omega)];exact e _ hi l
  · intro i hi l
    rw [drop,h _ (by omega),show (4+i)%4 = i%4 by omega]
    exact e _ hi l

/-- Two independent rows, used only to factor a four-ticket event
from the entire unused tail. -/
abbrev Rows := ℕ → Tape
def rows (v : Word) := Measure.infinitePi (fun _ : ℕ => iid v)
def front : Set Tape := Set.pi (↑(Finset.range 4)) (fun _ => {Rotor.right})
def locate (i : ℕ) : ℕ × ℕ := if i < 4 then (0,i) else (1,i-4)
def splice (x : Rows) (i : ℕ) := x (locate i).1 (locate i).2

theorem splice_law (v : Word) : MeasurePreserving splice (rows v) (iid v) := by
  have inj : Function.Injective locate := by
    intro i j e
    unfold locate at e
    split at e <;> split at e <;> simp_all
    omega
  let g := fun (x : (ℕ × ℕ) → Rotor) i => x (locate i)
  have gm : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  let c := (MeasurableEquiv.curry ℕ ℕ Rotor).symm
  have cm : Measurable c := c.measurable
  have lawrow : (rows v).map c = Measure.infinitePi (fun _ : ℕ × ℕ => mass v) :=
    Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => mass v)
  refine ⟨gm.comp cm,?_⟩
  change (rows v).map (g ∘ c) = _
  rw [← Measure.map_map gm cm,lawrow]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => mass v) inj

theorem front_pos {v : Word} (V : Both v) : iid v front ≠ 0 := by
  unfold iid front
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => (mass_pos V .right).ne'

theorem row_product (v : Word) (B : Set Tape) (mb : MeasurableSet B) :
    rows v ((fun x : Rows => x 0) ⁻¹' front ∩ (fun x : Rows => x 1) ⁻¹' B) =
      iid v front * iid v B := by
  have mf : MeasurableSet front := MeasurableSet.pi (Finset.countable_toSet _)
    (fun _ _ => measurableSet_singleton _)
  have e : (rows v).map (fun x => (x 0,x 1)) = (iid v).prod (iid v) :=
    Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => iid v) (by decide : (0:ℕ) ≠ 1)
  have m : Measurable (fun x : Rows => (x 0,x 1)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have r := congrArg (fun μ : Measure (Tape × Tape) => μ (front ×ˢ B)) e
  simp only [Measure.map_apply m (mf.prod mb),Measure.prod_prod] at r
  exact r

theorem restart_bound {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) (free : tag v a = none)
    (m n : ℕ) :
    iid v front * physicalLaw V a (Gap m n) ≤ physicalLaw V a (Gap (m+2) n) := by
  have pr := poses_measurable V a
  rw [physical_eq V ha,law,Measure.map_apply pr (gap_meas m n),
    Measure.map_apply pr (gap_meas (m+2) n),
    ← row_product v _ (pr (gap_meas _ _)),
    ← (splice_law v).measure_preimage (pr (gap_meas (m+2) n)).nullMeasurableSet]
  apply measure_mono
  intro x h
  have f : ∀ i, i < 4 → splice x i = .right := by
    intro i hi
    have r : x 0 i = .right := h.1 i (Finset.mem_range.mpr hi)
    simp [splice,locate,hi,r]
  have t : ∀ i, splice x (4+i) = x 1 i := by
    intro i
    simp [splice,locate,show ¬4+i < 4 by omega]
  obtain ⟨l,e⟩ := restart V ha free (splice x) (x 1) f t
  let p := poses V a (splice x)
  obtain ⟨u,w⟩ := two_first p l
  change p ∈ Gap (m+2) n
  rw [Gap]
  refine mem_iUnion.mpr ⟨3,u,?_⟩
  change drop 4 p ∈ Gap (m+1) n
  rw [Gap]
  refine mem_iUnion.mpr ⟨3,w,?_⟩
  have eq : drop 4 (drop 4 p) = poses V a (x 1) := by
    rw [← e]
    funext j
    change p (4+(4+j)) = p (8+j)
    rw [← Nat.add_assoc]
  change drop 4 (drop 4 p) ∈ Gap m n
  rw [eq]
  exact h.2

/-- m = 0 is the first lap. The lower bound uses the all-R event only.
The proof works without assuming that a lap ends almost surely. -/
theorem odd_infinite {v : Word} (V : Both v) {a : ℕ} (ha : a < size v)
    (free : tag v a = none) (bal : Balanced v) (m : ℕ) :
    ∫⁻ p, duration (2*m) p ∂physicalLaw V a = ∞ := by
  rw [expectation]
  induction m with
  | zero => exact first_infinite V ha free bal
  | succ m ih =>
    rw [Nat.mul_succ]
    have h := ENNReal.tsum_le_tsum (restart_bound V ha free (2*m))
    rw [ENNReal.tsum_mul_left,ih,ENNReal.mul_top (front_pos V)] at h
    exact top_unique h
end
end TurmiteLean.Redraw.Probability.Ports
