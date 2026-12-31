import MirrorProbability.Parity
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

def Slow (n : ℕ) : Set Tiles := {x | ¬∃ j m, m ≤ n ∧ Path x (entry 0) m (exitPort j)}

theorem slow_meas (n : ℕ) : MeasurableSet (Slow n) := by
  have h : MeasurableSet {x | ∃ j m, m ≤ n ∧ Path x (entry 0) m (exitPort j)} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.inter
    · by_cases e : m ≤ n <;> simp [e]
    · exact path_meas _ _ _
  exact h.compl

/-- The sum of the tails of the first upper passage time is infinite. This
uses no nonpercolation theorem. Finite mean would itself force exits. -/
theorem slow_diverges (v : Word) : ∑' n, plane v (Slow n) = ∞ := by
  by_contra h
  apply contradiction_normal v
  have hit : ∀ᵐ x ∂plane v, ∃ j, Arc x 0 j := by
    filter_upwards [ae_eventually_notMem (μ := plane v) (s := Slow) h] with x hx
    obtain ⟨n,e⟩ := hx.exists
    obtain ⟨j,m,_,p⟩ := not_not.mp (show ¬¬∃ j m, m ≤ n ∧ Path x (entry 0) m (exitPort j) from e)
    exact ⟨j,m,p⟩
  have one := (shift_preserves v 1).quasiMeasurePreserving.ae hit
  let S := fun n : ℕ => shift (-(n:ℤ)) ⁻¹' Slow n
  have total : ∑' n, plane v (S n) ≠ ∞ := by
    have eq (n : ℕ) : plane v (S n) = plane v (Slow n) :=
      (shift_preserves v _).measure_preimage (slow_meas n).nullMeasurableSet
    simpa only [eq] using h
  filter_upwards [one,ae_eventually_notMem total] with x h1 h2
  obtain ⟨j,p⟩ := h1
  refine ⟨⟨j+1,by simpa using p.slide⟩,?_⟩
  filter_upwards [h2] with n no
  rintro ⟨k,hk,b⟩
  apply no
  rintro ⟨i,m,hm,w⟩
  have c : Arc (shift (-(n:ℤ)) x) 0 i := ⟨m,w⟩
  have e : Arc x (-(n:ℤ)) (i + -(n:ℤ)) := by simpa using c.slide
  have := b.unique e
  have span := w.span
  simp only [entry,exitPort] at span
  omega

def Balanced (v : Word) := v.turns.count Rotor.left = v.turns.count Rotor.right

theorem fair_flip {v : Word} (bal : Balanced v) : (mass v).map other = mass v := by
  apply Measure.ext_of_singleton
  intro r
  have e : other ⁻¹' {r} = {other r} := by
    ext u; cases u <;> cases r <;> simp [other]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),e,
    mass_single,mass_single]
  unfold Balanced at bal
  cases r <;> simp [other,bal]

def turnAt (c : Cell) (t : Rotor) :=
  if (c.1+c.2)%2 = 0 then t else other t

theorem dir_preserves {v : Word} (bal : Balanced v) :
    MeasurePreserving directed (plane v) (plane v) := by
  have h (c : Cell) : Measurable (turnAt c) := .of_discrete
  refine ⟨Measurable.of_eval (fun c => (h c).comp (measurable_pi_apply c)),?_⟩
  have w := Measure.infinitePi_map_pi (fun _ : Cell => mass v) (f := turnAt) h
  have e (c : Cell) : (mass v).map (turnAt c) = mass v := by
    by_cases z : (c.1+c.2)%2 = 0
    · have : turnAt c = id := by funext t;simp [turnAt,z]
      rw [this,Measure.map_id]
    · have : turnAt c = other := by funext t;simp [turnAt,z]
      rw [this,fair_flip bal]
  simp only [e] at w
  exact w

def Avoid (n : ℕ) : Set (ℕ → Position) :=
  {p | ∀ i, 0 < i → i ≤ n → p i ≠ home}

theorem avoid_meas (n : ℕ) : MeasurableSet (Avoid n) := by
  simp only [Avoid,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  exact ((measurable_pi_apply (X := fun _ : ℕ => Position) i)
    (measurableSet_singleton home)).compl

theorem route_exit (x : Tiles) (p : Position) (h : 0 ≤ p.1.2) (b : (route x p).1.2 < 0) :
    ∃ j, route x p = exitPort j := by
  unfold route at *
  dsimp only at b ⊢
  generalize Parity.turn _ _ = d at b ⊢
  refine ⟨(neighbour p.1 d).1,?_⟩
  obtain ⟨⟨i,j⟩,s⟩ := p
  cases d <;> simp [neighbour,exitPort] at * <;> omega

theorem upper_home (x : Tiles) (p : Position) (h : 0 ≤ p.1.2) :
    route x p ≠ home := by
  unfold route
  dsimp only
  generalize Parity.turn _ _ = d
  cases d <;> simp [neighbour,home]
  omega

variable {v : Word} (V : Both v) {a : ℕ}

theorem upper_prefix (ha : a < size v) (free : tag v a = none)
    (y : Fields) (n : ℕ) (slow : directed (layer y 0) ∈ Slow n) :
    poses V a ((scan V a).read y) ∈ Avoid n := by
  let x := directed (layer y 0)
  let s := state V a y
  have track (m : ℕ) (le : m ≤ n) :
      Path x (entry 0) m (s m).pos ∧ 0 ≤ (s m).pos.1.2 ∧ Proper (s m).pos ∧
      view V a y m = view V a y 0 ∧ (0 < m → (s m).pos ≠ home) := by
    induction m with
    | zero => exact ⟨.nil _,by change (0:ℤ) ≤ 0;omega,proper_home,rfl,by omega⟩
    | succ m ih =>
      obtain ⟨p,up,pr,eq,_⟩ := ih (by omega)
      have same (c : Cell) (hc : 0 ≤ c.2) : view V a y 0 c = directed x c := by
        have virgin0 : virgin (s 0) c := ⟨rfl,rfl⟩
        change plan v (s 0) (layer y 0) c = directed (directed (layer y 0)) c
        rw [plan,ite_eq_left virgin0, show (s 0).opening c = a from rfl, free]
        simp only [upper,ite_eq_left hc,directed,Option.getD_none]
        split <;> simp [other_other]
      have st := stable V a ha y m
      have e : (s (m+1)).pos = route x (s m).pos := by
        rw [oriented x _ pr]
        refine st.1.trans ?_
        rw [eq]
        change next (view V a y 0) (s m).pos = _
        simp only [next,same _ up]
      have p' : Path x (entry 0) (m+1) (s (m+1)).pos := by
        rw [e];exact p.cat (.cons up (.nil _))
      have ne : (s (m+1)).pos ≠ home := by rw [e];exact upper_home _ _ up
      refine ⟨p',?_,p'.proper proper_home,(st.2 ne).trans eq,fun _ => ne⟩
      by_contra! b
      rw [e] at b
      obtain ⟨j,hj⟩ := route_exit x _ up b
      exact slow ⟨j,m+1,le,by rw [e,hj] at p';exact p'⟩
  exact fun i hi le => (track i le).2.2.2.2 hi

/-- Expected duration as the tail sum, with +∞ for a non-return. -/
theorem first_infinite (ha : a < size v) (free : tag v a = none) (bal : Balanced v) :
    ∑' n, physicalLaw V a (Avoid n) = ∞ := by
  let F := poses V a ∘ (scan V a).read
  let G := directed ∘ (fun y : Fields => layer y 0)
  have P : MeasurePreserving (fun y : Fields => layer y 0) (Policy.planes v) (plane v) :=
    ⟨Measurable.of_eval (fun c => measurable_pi_apply (0,c)),
     Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Addr => mass v)
       (f := fun c : Cell => (0,c)) (by intro b c e;exact congrArg Prod.snd e)⟩
  have Q : MeasurePreserving G (Policy.planes v) (plane v) := (dir_preserves bal).comp P
  have H : MeasurePreserving F (Policy.planes v) (physicalLaw V a) := by
    refine ⟨(poses_measurable V a).comp (scan V a).read_meas,?_⟩
    rw [physical_eq V ha,law,← (scan V a).deferred v,Measure.map_map (poses_measurable _ _) (scan V a).read_meas]
  apply top_unique
  rw [← slow_diverges v]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← Q.measure_preimage (slow_meas n).nullMeasurableSet,
    ← H.measure_preimage (avoid_meas n).nullMeasurableSet]
  exact measure_mono (fun y hy => upper_prefix V ha free y n hy)
end
end TurmiteLean.Redraw.Probability.Ports
