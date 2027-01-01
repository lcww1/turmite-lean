import Home
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
variable {v : Word}
open scoped symmDiff


abbrev Weather := ℕ → Tiles
def weather (v : Word) := Measure.infinitePi fun _ : ℕ => plane v
instance weatherProb (v : Word) : IsProbabilityMeasure (weather v) := by
  unfold weather;infer_instance
def rest (w : Weather) : Weather := fun i => w (i+1)

theorem weatherSplit (v : Word) :
    MeasurePreserving (fun w : Weather => (w 0,rest w)) (weather v)
      ((plane v).prod (weather v)) := by
  let pair := fun w : ℕ → Weather => (w 0,w 1)
  let Q := MeasurableEquiv.curry ℕ ℕ Tiles
  let P := Measure.infinitePi (fun _ : ℕ × ℕ => plane v)
  let W := Measure.infinitePi (fun _ : ℕ => weather v)
  let mix := fun w : ℕ × ℕ → Tiles => fun i => w (Home.addr i)
  have mm : Measurable mix := Measurable.of_eval fun _ => measurable_pi_apply _
  have g : P.map mix = weather v :=
    Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℕ × ℕ => plane v) (f:=Home.addr)
      (by intro i j e;cases i <;> cases j <;> simp_all [Home.addr])
  have q : P.map Q = W := Measure.infinitePi_map_curry (fun _ _ : ℕ => plane v)
  have r : W.map pair = (weather v).prod (weather v) :=
    Measure.infinitePi_map_eval_prod (P:=fun _ : ℕ => weather v) (by decide : (0:ℕ) ≠ 1)
  have p : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have a : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
  have b := a.prod (MeasurePreserving.id (weather v))
  have m : Measurable (fun w : Weather => (w 0,rest w)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)
  refine ⟨m,?_⟩
  have e : (fun w : Weather => (w 0,rest w)) ∘ mix =
      (Prod.map (fun w : Weather => w 0) id ∘ pair) ∘ Q := by
    funext f;exact Prod.ext rfl (funext fun j => rfl)
  calc
    _ = (P.map mix).map (fun w : Weather => (w 0,rest w)) := by rw [g]
    _ = _ := by rw [Measure.map_map m mm,e,← Measure.map_map (b.measurable.comp p) Q.measurable,
      q,← Measure.map_map b.measurable p,r,b.map_eq]

end
end TurmiteLean.Redraw.Probability.Bias
