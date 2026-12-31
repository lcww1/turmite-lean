import MirrorProbability.Escape

/-! The half-plane theorem applied simultaneously at all return times,
including finite edits chosen by the history of the walk. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
open Ports Ports.Strip
noncomputable section

/-- Before exiting, the upper path agrees with the frozen directed walk. -/
theorem follow_upper {r g : Tiles} (same : ∀ c : Cell, 0 ≤ c.2 → g c = r c)
    {p q : Position} {n : ℕ} (a : Path (directed r) p n q) (pr : Proper p) :
    follow g p n = q := by
  induction a with
  | nil => rfl
  | @cons p q n pos _ ih =>
    have eq : route (directed r) p = next g p := by
      rw [oriented _ _ pr]
      have e : directed (directed r) p.1 = g p.1 := by
        rw [same _ pos]
        unfold directed
        split <;> simp_all only [other_other]
      simp only [next,e]
    rw [show n+1=1+n by omega,follow_add]
    change follow g (next g p) n = q
    rw [← eq]
    exact ih (by rw [eq];exact proper_next _ pr)

/-- The initial vertical edge and the downward crossing are fixed by
edge reflection. A finite upper arc therefore closes the mirrored walk. -/
theorem close_arc {r g : Tiles} (same : ∀ c : Cell, 0 ≤ c.2 → g c = r c)
    (symm : ∀ c, g (mirror c) = g c) {j : ℤ} (a : Arc (directed r) 0 j) :
    ∃ L, Closed g L := by
  obtain ⟨n,h⟩ := a
  have f : follow g home n = exitPort j := follow_upper same h proper_home
  have npos : 0 < n := by
    cases n with
    | zero =>
      have := congrArg (fun p : Position => p.1.2) f
      simp [follow,home,exitPort] at this
    | succ => omega
  have fix : mirrorPosition (follow g home n) = follow g home n := by
    rw [f]
    simp [mirrorPosition,mirror,exitPort,mirrorSide,Side.opposite,neighbour]
  have later := reflected g symm home n
  rw [fix, ← follow_add, mirrorPosition_home] at later
  have H := period_spec (r := g) ⟨n+n,by omega,later⟩
  exact ⟨_,H.1,H.2.1,H.2.2⟩

def SafePlane := Robust (fun y => ∀ i, ∃ j, Arc (directed y) i j)

variable {v : Word} (V : Both v) (a : ℕ)

include V in
theorem safe_layers : ∀ᵐ y ∂Policy.planes v, ∀ k, SafePlane (layer y k) := by
  apply ae_all_iff.mpr
  intro k
  have mp : MeasurePreserving (fun y : Fields => layer y k) (Policy.planes v) (plane v) :=
    ⟨Measurable.of_eval (fun c => measurable_pi_apply (k,c)),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Addr => mass v)
        (f := fun c => (k,c)) (by intro b c e; exact congrArg Prod.snd e)⟩
  exact mp.quasiMeasurePreserving.ae (edited_half_plane V)

theorem closed_view (ha : a < size v) (y : Fields) (t : ℕ)
    (atHome : (state V a y t).pos = home)
    (good : tag v a = none → ∀ k, SafePlane (layer y k)) :
    ∃ L, Closed (view V a y t) L := by
  let x := (scan V a).read y
  let D := fun k => byTurn V (x k)
  let s := state V a y t
  let r := layer y (epoch V a x t)
  have G : Good v s := walk_good D ha t
  have zero := home_reset G atHome
  obtain ⟨S,hS⟩ := limited a ha D t
  have eq (c : Cell) (hc : c ∉ S) : view V a y t c = (tag v a).getD (r (upper c)) := by
    have virgin' : virgin s c := by simp [virgin,zero]
    have init : s.opening c = a := (hS c hc).1
    change plan v s r c = _
    rw [plan,ite_eq_left virgin',init]
  cases e : tag v a with
  | some z =>
    have ret := contour_closes (view V a y t) S z (fun c hc => by rw [eq c hc,e];rfl) home
    have k := period_spec ret
    exact ⟨_,k.1,k.2.1,k.2.2⟩
  | none =>
    have safe := good e (epoch V a x t)
    let g := fun c : Cell => if 0 ≤ c.2 then view V a y t c else r c
    have off (c : Cell) (hc : c ∉ S) : g c = r c := by
      unfold g
      split
      · rename_i h
        rw [eq c hc,e,upper,ite_eq_left h]
        rfl
      · rfl
    obtain ⟨j,p⟩ := safe S g off 0
    exact close_arc (r := g) (fun c h => (ite_eq_left h).symm) (plan_symm s G.sym r) p

theorem recurrent_fields (ha : a < size v) (y : Fields)
    (good : tag v a = none → ∀ k, SafePlane (layer y k)) :
    Recurrent (poses V a ((scan V a).read y)) := by
  intro t atHome
  change (state V a y t).pos = home at atHome
  obtain ⟨L,hL⟩ := closed_view V a ha y t atHome good
  by_contra no
  have never (n : ℕ) (hn : 0 < n) : (state V a y (t+n)).pos ≠ home := fun e => no ⟨n,hn,e⟩
  have track (n : ℕ) :
      (state V a y (t+n)).pos = follow (view V a y t) home n ∧
      view V a y (t+n) = view V a y t := by
    induction n with
    | zero => exact ⟨atHome,rfl⟩
    | succ n ih =>
      have w := stable V a ha y (t+n)
      exact ⟨by rw [Nat.add_succ,w.1,ih.1,ih.2,follow],
        (w.2 (never (n+1) (by omega))).trans ih.2⟩
  exact never L hL.positive ((track L).1.trans hL.back)

/-- Actual uniform colour draws. All returns at once, including time zero. -/
theorem recurrence (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, Recurrent p := by
  rw [physical_eq V ha,law,← (scan V a).deferred v,
    Measure.map_map (poses_measurable V a) (scan V a).read_meas,
    ae_map_iff ((poses_measurable V a).comp (scan V a).read_meas).aemeasurable rec_meas]
  exact (safe_layers V).mono fun y hy => recurrent_fields V a ha y (fun _ => hy)

/-- For shifted starts the deterministic closure proof still suffices. -/
theorem shifted (ha : a < size v) (locked : tag v a ≠ none) :
    ∀ᵐ p ∂physicalLaw V a, Recurrent p := by
  rw [physical_eq V ha,law,← (scan V a).deferred v,
    Measure.map_map (poses_measurable V a) (scan V a).read_meas,
    ae_map_iff ((poses_measurable V a).comp (scan V a).read_meas).aemeasurable rec_meas]
  exact Eventually.of_forall (fun y => recurrent_fields V a ha y (fun e => (locked e).elim))

theorem unbounded_returns (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, ∀ m, ∃ t, m ≤ t ∧ p t = home := by
  have start : ∀ᵐ p ∂physicalLaw V a, p 0 = home := by
    rw [physical_eq V ha,law,ae_map_iff (p := fun p => p 0 = home) (poses_measurable V a).aemeasurable
      ((measurable_pi_apply (X := fun _ : ℕ => Position) 0) (measurableSet_singleton home))]
    exact Eventually.of_forall fun _ => rfl
  filter_upwards [start,recurrence V a ha] with p h u
  exact unbounded h u

end
end TurmiteLean.Redraw.Probability
