import Phase.Transcript
import Phase.Singularity
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


theorem lawful (V : Both v) (k : ℕ) (X : Mask) (h : AnyKey v X) :
    ∀ᵐ w ∂weather v, legal k X w := by
  induction k generalizing X with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ k ih =>
    have p : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [p.quasiMeasurePreserving.ae (actualLap V h).2,
      future (P:=legal k) v X ih] with w e j
    exact ⟨e.1,j e.2⟩

theorem cylinderMeas (l : List Mask) : MeasurableSet (cylinder l) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons x l ih =>
    exact ((weatherSplit coin).measurable ((mfit x).prod ih))

def games (k : ℕ) := {l : List Mask | ∃ w, legal k ∅ w ∧ tickets k ∅ w = l}

abbrev Game (k : ℕ) := ↥(games k)

def sample (i : Game k) : Weather := i.property.choose

theorem sampleOk (i : Game k) : legal k ∅ (sample i) ∧ tickets k ∅ (sample i) = i.val :=
  i.property.choose_spec

def lettersDrawn : List Mask → List Rotor
  | [] => []
  | x :: l => (x.toList.map Prod.snd) ++ lettersDrawn l

theorem drawsLe (k : ℕ) (X : Mask) (w : Weather) :
    2 * (lettersDrawn (tickets k X w)).length ≤ elapsed k X w := by
  induction k generalizing X w with
  | zero => simp [tickets,lettersDrawn,elapsed]
  | succ k ih =>
    rw [tickets,lettersDrawn,List.length_append,List.length_map,Finset.length_toList,elapsed]
    have d : (ticket X (w 0)).card ≤ spanOf (board X (w 0)) :=
      Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_range _).le)
    have := ih (advance X (w 0)) (rest w)
    omega

def weightOf (v : Word) (l : List Rotor) : ℝ≥0∞ :=
  (l.map fun z => mass v {z}).prod

theorem rowWeight (v : Word) {f : Tiles} {X : Mask} (h : f ∈ fits X) :
    weight v X = weightOf v (X.toList.map Prod.snd) := by
  have a : Set.InjOn Prod.fst (X : Set (Cell × Rotor)) := by
    intro i m j n e
    exact Prod.ext e (by rw [← h i m,← h j n,e])
  rw [product_weight v h,Finset.prod_image a,weightOf,List.map_map,Finset.prod_map_toList]
  exact Finset.prod_congr rfl fun i m => by simp [h i m]

theorem likelihood (v : Word) (l : List Mask) (w : Weather) (h : w ∈ cylinder l) :
    weather v (cylinder l) = weightOf v (lettersDrawn l) := by
  induction l generalizing w with
  | nil => simp [cylinder,lettersDrawn,weightOf]
  | cons X l ih =>
    have a := (weatherSplit v).measure_preimage ((mfit X).prod (cylinderMeas l)).nullMeasurableSet
    change weather v (cylinder (X::l)) = _ at a
    rw [a,Measure.prod_prod,ih (rest w) h.2]
    change weight v X * _ = _
    rw [rowWeight v h.1,lettersDrawn,weightOf,weightOf,weightOf,List.map_append,List.prod_append]

theorem partition (V : Both v) (k : ℕ) (F : Weather → ℝ≥0∞)
    (const : ∀ w u, legal k ∅ w → u ∈ cylinder (tickets k ∅ w) → F u = F w) :
    (∫⁻ w, F w ∂weather v) =
      ∑' i : Game k, F (sample i) * weightOf v (lettersDrawn i.val) := by
  let f := fun i : Game k => (cylinder i.val).indicator (fun _ => F (sample i))
  have eq : F =ᵐ[weather v] fun w => ∑' i, f i w := by
    filter_upwards [lawful V k ∅ ⟨(home_good v).1,_,blank⟩] with w h
    let i : Game k := ⟨tickets k ∅ w,w,h,rfl⟩
    have m : w ∈ cylinder i.val := selfTicket _ _ _
    rw [tsum_eq_single i]
    · unfold f;rw [Set.indicator_of_mem m]
      exact const _ w (sampleOk i).1 (by rw [(sampleOk i).2];exact m)
    · intro j n
      apply Set.indicator_of_notMem
      intro a
      have p := (recover (w:=sample j) (u:=w) (sampleOk j).1
        (by rw [(sampleOk j).2];exact a)).2.1
      exact n (Subtype.ext ((sampleOk j).2.symm.trans p.symm))
  have m (i : Game k) : Measurable (f i) := measurable_const.indicator (cylinderMeas i.val)
  rw [lintegral_congr_ae eq,lintegral_tsum (fun i => (m i).aemeasurable)]
  apply tsum_congr
  intro i
  unfold f
  simp only [lintegral_indicator_const (cylinderMeas i.val)]
  rw [likelihood v _ (sample i) (by rw [← (sampleOk i).2];exact selfTicket _ _ _)]

end
end TurmiteLean.Redraw.Probability.Phase
