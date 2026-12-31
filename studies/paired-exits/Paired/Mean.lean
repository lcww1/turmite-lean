import Paired.Geometry
import Paired.Span
/-! Passage from the first directed layer to the second observed gap.
The comparison takes place on one common field space, before marginalising. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

variable {v : Word} (V : Both v) {a : ℕ}

theorem initial_arc (ha : a < size v) (free : tag v a = none) (y : Fields)
    {n : ℕ} (A : Lap (poses V a ((scan V a).read y)) 0 n) {j : ℤ}
    (exit : poses V a ((scan V a).read y) (n/2) = exitPort j) :
    Arc (directed (layer y 0)) 0 j := by
  let x := (scan V a).read y
  let s := state V a y
  let r := directed (layer y 0)
  obtain ⟨g,C,_,_⟩ := lift_lap V x ha A (zero_key V x free)
  have same (c : Cell) (hc : 0 ≤ c.2) : view V a y 0 c = directed r c := by
    have z : virgin (s 0) c := ⟨rfl,rfl⟩
    change plan v (s 0) (layer y 0) c = directed (directed (layer y 0)) c
    rw [plan,ite_eq_left z, show (s 0).opening c = a from rfl,free]
    simp only [upper,ite_eq_left hc,directed,Option.getD_none]
    split <;> simp [other_other]
  have track (k : ℕ) (le : k ≤ n/2) :
      Path r (entry 0) k (s k).pos ∧ view V a y k = view V a y 0 := by
    induction k with
    | zero => exact ⟨.nil _,rfl⟩
    | succ k ih =>
      obtain ⟨q,eq⟩ := ih (by omega)
      have up : 0 ≤ (s k).pos.1.2 := by
        have e := C.track k (by omega)
        rw [Nat.zero_add] at e
        change 0 ≤ (poses V a x k).1.2
        rw [e]
        exact HalfLap.firstHalf C.closed C.sym (by omega)
      have st := stable V a ha y k
      have step : (s (k+1)).pos = route r (s k).pos := by
        rw [oriented r _ (q.proper proper_home)]
        refine st.1.trans ?_
        rw [eq]
        change next (view V a y 0) (s k).pos = _
        simp only [next,same _ up]
      have ne : (s (k+1)).pos ≠ home := by rw [step];exact upper_home _ _ up
      refine ⟨?_,(st.2 ne).trans eq⟩
      rw [step]
      exact q.cat (.cons up (.nil _))
  have e : (s (n/2)).pos = exitPort j := exit
  exact ⟨n/2,e ▸ (track (n/2) le_rfl).1⟩

theorem Lap.land {p : Trace} {n : ℕ} (A : Lap p 0 (n+1)) : p ∈ landing n := by
  constructor
  · intro i hi le
    simpa only [Nat.zero_add] using A.first i hi (by omega)
  · simpa only [mem_ofPred_eq,Nat.zero_add] using A.back

/-- Rightward span exceeding b forces at least 2(b+2) moves on lap two. -/
theorem forces_second (ha : a < size v) (free : tag v a = none) (y : Fields)
    (R : Recurrent (poses V a ((scan V a).read y))) {b : ℕ}
    (tail : directed (layer y 0) ∈ rightTail b) :
    poses V a ((scan V a).read y) ∈ Gap 1 (2*b+3) := by
  let x := (scan V a).read y
  obtain ⟨n,A⟩ := next_lap R (t := 0) rfl
  cases n with
  | zero => exact (Nat.lt_irrefl _ A.pos).elim
  | succ n =>
    have h : poses V a x (n+1) = home := by simpa only [Nat.zero_add] using A.back
    obtain ⟨m,B⟩ := next_lap R h
    obtain ⟨⟨j,e,_,_,bound⟩,_,_⟩ := first_two V x ha free A B
    rw [Nat.zero_add] at e
    have arc := initial_arc V ha free y A e
    obtain ⟨k,hk,ar⟩ := tail
    have eq := arc.unique ar
    rw [Gap]
    refine mem_iUnion.mpr ⟨n,A.land,?_⟩
    change drop (n+1) (poses V a x) ∈ Avoid (2*b+3)
    intro i hi le
    exact B.first i hi (by omega)

theorem second_tail (ha : a < size v) (free : tag v a = none) (bal : Balanced v) (n : ℕ) :
    plane v (directed ⁻¹' rightTail n) ≤ physicalLaw V a (Gap 1 n) := by
  let F := poses V a ∘ (scan V a).read
  have P : MeasurePreserving (fun y : Fields => layer y 0) (Policy.planes v) (plane v) :=
    ⟨Measurable.of_eval (fun c => measurable_pi_apply (0,c)),
     Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Addr => mass v)
       (f := fun c : Cell => (0,c)) (by intro b c e;exact congrArg Prod.snd e)⟩
  have H : MeasurePreserving F (Policy.planes v) (physicalLaw V a) := by
    refine ⟨(poses_measurable V a).comp (scan V a).read_meas,?_⟩
    rw [physical_eq V ha,law,← (scan V a).deferred v,
      Measure.map_map (poses_measurable _ _) (scan V a).read_meas]
  have meas := (dir_preserves bal).measurable (rightTail_meas n)
  rw [← P.measure_preimage meas.nullMeasurableSet,
      ← H.measure_preimage (gap_meas 1 n).nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [safe_layers V] with y good hy
  have b := forces_second V ha free y (recurrent_fields V a ha y (fun _ => good)) (b := n) hy
  rw [Gap] at b
  obtain ⟨i,a1,a2⟩ := mem_iUnion.mp b
  change F y ∈ Gap 1 n
  rw [Gap]
  refine mem_iUnion.mpr ⟨i,a1,?_⟩
  change drop (i+1) (F y) ∈ Avoid n
  change drop (i+1) (F y) ∈ Avoid (2*n+3) at a2
  exact fun k pos le => a2 k pos (by omega)

theorem even_infinite (ha : a < size v) (free : tag v a = none)
    (bal : Balanced v) (m : ℕ) :
    ∫⁻ p, duration (2*m+1) p ∂physicalLaw V a = ∞ := by
  rw [expectation]
  induction m with
  | zero =>
    exact top_unique ((first_right_span V bal).symm.le.trans
      (ENNReal.tsum_le_tsum (second_tail V ha free bal)))
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
    have h := ENNReal.tsum_le_tsum (restart_bound V ha free (2*m+1))
    rw [ENNReal.tsum_mul_left,ih,ENNReal.mul_top (front_pos V)] at h
    exact top_unique h

/-- Numbered from zero. This is the physical uniform colour law. -/
theorem all_infinite (ha : a < size v) (free : tag v a = none)
    (bal : Balanced v) (m : ℕ) :
    ∫⁻ p, duration m p ∂physicalLaw V a = ∞ := by
  rcases (show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega) with e|e
  · exact e.symm ▸ odd_infinite V ha free bal (m/2)
  · exact e.symm ▸ even_infinite V ha free bal (m/2)

end
end TurmiteLean.Redraw.Probability.Paired
