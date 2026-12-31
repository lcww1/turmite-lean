import Home.Mean

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

variable {v : Word}

/-- One draw for each possible current mask. Only one component is read. -/
abbrev Menu := Mask → Mask
abbrev Stream := ℕ → Menu

def trans (_V : Both v) (x : Mask) : Measure Mask :=
  Measure.sum fun y => kernel v x y • Measure.dirac y

instance trans_prob (V : Both v) (x : Mask) : IsProbabilityMeasure (trans V x) := by
  constructor
  simp [trans,Measure.sum_apply,Measure.smul_apply,rows V]

theorem atom (V : Both v) (x y : Mask) : trans V x {y} = kernel v x y := by
  rw [trans,Measure.sum_apply_of_countable,tsum_eq_single y]
  · simp
  · intro z h
    simp [h]

def menu (V : Both v) : Measure Menu := Measure.infinitePi (trans V)
instance menu_prob (V : Both v) : IsProbabilityMeasure (menu V) := by unfold menu; infer_instance
def law (V : Both v) : Measure Stream := Measure.infinitePi fun _ : ℕ => menu V
instance law_prob (V : Both v) : IsProbabilityMeasure (law V) := by unfold law; infer_instance

def skip (w : Stream) : Stream := fun i => w (i+1)
def first (x y : Mask) : Set Menu := {w | w x = y}

theorem first_meas (x y : Mask) : MeasurableSet (first x y) :=
  (measurable_pi_apply (X := fun _ : Mask => Mask) x) (measurableSet_singleton y)

theorem first_prob (V : Both v) (x y : Mask) : menu V (first x y) = kernel v x y := by
  have e := congrArg (fun μ : Measure Mask => μ {y}) (Measure.infinitePi_map_eval (trans V) x)
  simp only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),atom] at e
  exact e

/-- Splicing the first draw of row zero to all of row one gives a fresh stream. -/
def addr : ℕ → ℕ × ℕ | 0 => (0,0) | n+1 => (1,n)
def join (w : ℕ → Stream) : Stream := fun i => w (addr i).1 (addr i).2

theorem join_law (V : Both v) : MeasurePreserving join
    (Measure.infinitePi (fun _ : ℕ => law V)) (law V) := by
  have inj : Function.Injective addr := by
    intro i j e
    cases i <;> cases j <;> simp_all [addr]
  let g := fun (w : (ℕ × ℕ) → Menu) i => w (addr i)
  have gm : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  let c := (MeasurableEquiv.curry ℕ ℕ Menu).symm
  have cm : Measurable c := c.measurable
  have ec : (Measure.infinitePi (fun _ : ℕ => law V)).map c =
      Measure.infinitePi (fun _ : ℕ × ℕ => menu V) :=
    Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => menu V)
  refine ⟨gm.comp cm,?_⟩
  change Measure.map (g ∘ c) _ = _
  rw [← Measure.map_map gm cm,ec]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => menu V) inj

def branch (x y : Mask) (B : Set Stream) : Set Stream :=
  {w | w 0 x = y} ∩ skip ⁻¹' B

theorem branch_meas (x y : Mask) {B : Set Stream} (h : MeasurableSet B) :
    MeasurableSet (branch x y B) :=
  ((measurable_pi_apply (X := fun _ : ℕ => Menu) 0) (first_meas x y)).inter
    ((show Measurable skip from Measurable.of_eval fun _ => measurable_pi_apply _) h)

theorem factor (V : Both v) (x y : Mask) {B : Set Stream} (h : MeasurableSet B) :
    law V (branch x y B) = kernel v x y * law V B := by
  let A := (fun w : Stream => w 0) ⁻¹' first x y
  have m : MeasurableSet A := (measurable_pi_apply _) (first_meas _ _)
  have a : law V A = kernel v x y := by
    have e := congrArg (fun μ : Measure Menu => μ (first x y))
      (Measure.infinitePi_map_eval (fun _ : ℕ => menu V) 0)
    simp only [Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Menu) 0) (first_meas x y),first_prob] at e
    exact e
  let u := fun w : ℕ → Stream => (w 0,w 1)
  have em : Measurable u := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have e : (Measure.infinitePi (fun _ : ℕ => law V)).map u = (law V).prod (law V) :=
    Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => law V) (by decide : (0:ℕ) ≠ 1)
  have r := congrArg (fun μ : Measure (Stream × Stream) => μ (A ×ˢ B)) e
  simp only [Measure.map_apply em (m.prod h),Measure.prod_prod,a] at r
  rw [← (join_law V).measure_preimage (branch_meas x y h).nullMeasurableSet]
  exact r

/-- Number of reset instants at boundaries 1 through n. -/
def visits : ℕ → Mask → Stream → ℕ
  | 0,_,_ => 0
  | n+1,x,w => (if w 0 x = ∅ then 1 else 0) + visits n (w 0 x) (skip w)

theorem split_event (n : ℕ) (x : Mask) (A : ℕ → Prop) :
    {w | A (visits (n+1) x w)} =
    ⋃ y, branch x y {w | A ((if y = ∅ then 1 else 0) + visits n y w)} := by
  ext w
  simp [branch,visits]

theorem count_meas (n : ℕ) (x : Mask) (A : ℕ → Prop) :
    MeasurableSet {w | A (visits n x w)} := by
  induction n generalizing x A with
  | zero => by_cases h : A 0 <;> simp [visits,h]
  | succ n ih =>
    rw [split_event]
    exact MeasurableSet.iUnion fun y => branch_meas _ _ (ih y fun i => A (_ + i))

theorem condition (V : Both v) (n : ℕ) (x : Mask) (A : ℕ → Prop) :
    law V {w | A (visits (n+1) x w)} =
    ∑' y, kernel v x y * law V {w | A ((if y = ∅ then 1 else 0) + visits n y w)} := by
  rw [split_event]
  have h (y : Mask) := count_meas n y (fun i => A ((if y = ∅ then 1 else 0) + i))
  rw [measure_iUnion _ (fun y => branch_meas _ _ (h y))]
  · exact tsum_congr fun y => factor V _ _ (h y)
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ a b => ne (a.1.symm.trans b.1)

theorem survival (V : Both v) (n : ℕ) (x : Mask) :
    law V {w | visits n x w = 0} = tail v n x := by
  induction n generalizing x with
  | zero => simp [visits,tail]
  | succ n ih =>
    rw [condition V n x (fun i => i = 0),tail,advance]
    apply tsum_congr
    intro y
    by_cases h : y = ∅ <;> simp [kill,h,ih]

theorem reset_mean (V : Both v) :
    ∑' n, law V {w | visits n ∅ w = 0} = ∞ := by
  simp_rw [survival V]
  exact infinite_wait V

end
end TurmiteLean.Redraw.Probability.Home
