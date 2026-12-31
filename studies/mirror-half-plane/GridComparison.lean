import MirrorProbability.Return

/-! Historical comparison with the conditional square-grid proof.
This optional module is outside the imports of MirrorProbability. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section

/-- Harris at and below the fair point in the two rotated graphs. Each cell
indexes one bond of the chosen graph, open when its rotor equals s. -/
def Harris (v : Word) : Prop :=
  ∀ s : Rotor, (∀ r : Rotor, mass v {s} ≤ mass v {r}) →
    ∀ᵐ r ∂plane v, FiniteClusters s r

variable {v : Word} (V : Both v) (a : ℕ)

theorem grid_layers (h : Harris v) :
    ∀ᵐ y ∂Policy.planes v, ∀ k, ∃ s, FiniteClusters s (layer y k) := by
  obtain ⟨s,minimal⟩ : ∃ s : Rotor, ∀ r : Rotor, mass v {s} ≤ mass v {r} := by
    rcases le_total (mass v {Rotor.left}) (mass v {Rotor.right}) with l|l
    · exact ⟨.left, by intro r; cases r <;> first | exact l | exact le_rfl⟩
    · exact ⟨.right, by intro r; cases r <;> first | exact l | exact le_rfl⟩
  apply ae_all_iff.mpr
  intro k
  let f := fun y : Fields => layer y k
  have hm : Measurable f := Measurable.of_eval (fun c => measurable_pi_apply (k,c))
  have eq : (Policy.planes v).map f = plane v :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Addr => mass v)
      (f := fun c : Cell => (k,c)) (by intro b c e; exact congrArg Prod.snd e)
  apply ae_of_ae_map (f := f) hm.aemeasurable (p := fun g => ∃ r, FiniteClusters r g)
  rw [eq]
  exact (h s minimal).mono (fun _ t => ⟨s,t⟩)

theorem grid_closed_view (ha : a < size v) (y : Fields) (t : ℕ)
    (atHome : (state V a y t).pos = home)
    (good : tag v a = none → ∀ k, ∃ s, FiniteClusters s (layer y k)) :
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
    obtain ⟨q,hq⟩ := good e (epoch V a x t)
    let g := fun c : Cell => if 0 ≤ c.2 then view V a y t c else r c
    have hc : FiniteClusters q g := by
      apply edited hq S
      intro c m
      unfold g
      split
      · rename_i h
        rw [eq c m,e,upper,ite_eq_left h]
        rfl
      · rfl
    exact cut (r := g) (fun c h => (ite_eq_left h).symm) (plan_symm s G.sym r) (finite_loop hc)

theorem grid_recurrent_fields (ha : a < size v) (y : Fields)
    (good : tag v a = none → ∀ k, ∃ s, FiniteClusters s (layer y k)) :
    Recurrent (poses V a ((scan V a).read y)) := by
  intro t atHome
  change (state V a y t).pos = home at atHome
  obtain ⟨L,hL⟩ := grid_closed_view V a ha y t atHome good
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
theorem via_clusters (ha : a < size v) (hyp : tag v a = none → Harris v) :
    ∀ᵐ p ∂physicalLaw V a, Recurrent p := by
  rw [physical_eq V ha,law,← (scan V a).deferred v,
    Measure.map_map (poses_measurable V a) (scan V a).read_meas,
    ae_map_iff ((poses_measurable V a).comp (scan V a).read_meas).aemeasurable rec_meas]
  by_cases h : tag v a = none
  · exact (grid_layers (hyp h)).mono fun y hy => grid_recurrent_fields V a ha y (fun _ => hy)
  · exact Eventually.of_forall (fun y => grid_recurrent_fields V a ha y (fun e => (h e).elim))
end
end TurmiteLean.Redraw.Probability


/-! Reduce the diagonal hypothesis to the ordinary square grid. Edges in
the two positive coordinate directions index all undirected bonds once. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability.Square
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section

abbrev Vertex := ℤ × ℤ
abbrev Edge := Vertex × Bool

def tip (e : Edge) : Vertex :=
  if e.2 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)

inductive Reach (b : Edge → Bool) (a : Vertex) : Vertex → Prop where
  | refl : Reach b a a
  | step {u w : Vertex} {e : Edge} : Reach b a u → b e = true →
      (u = e.1 ∧ w = tip e) ∨ (w = e.1 ∧ u = tip e) → Reach b a w

/-- The only external input. Ordinary independent square-lattice bonds,
open probability at most one half, including equality. -/
def Nonpercolation : Prop :=
  ∀ (μ : Measure Bool) [IsProbabilityMeasure μ], μ {true} ≤ μ {false} →
    ∀ᵐ b ∂Measure.infinitePi (fun _ : Edge => μ), ∀ a, {z | Reach b a z}.Finite

def offset (s : Rotor) : ℤ := if s = .right then 0 else 1

def vertex (s : Rotor) (z : Vertex) : Cell :=
  (z.1 + z.2 + offset s, z.1 - z.2)

def coord (s : Rotor) (c : Cell) : Vertex :=
  ((c.1 + c.2 - offset s) / 2, (c.1 - c.2 - offset s) / 2)

theorem left_inv (s : Rotor) (z : Vertex) : coord s (vertex s z) = z := by
  simp [coord,vertex, Prod.ext_iff]
  constructor <;> omega

/-- Each horizontal edge rises and each vertical edge falls. -/
def site (s : Rotor) (e : Edge) : Cell :=
  let a := vertex s e.1
  if e.2 then a else (a.1,a.2-1)

def bond (s : Rotor) (c : Cell) : Edge := (coord s (lo s c), decide (rising s c))

theorem corners (s : Rotor) (c : Cell) :
    vertex s (bond s c).1 = lo s c ∧ vertex s (tip (bond s c)) = hi s c ∧
    site s (bond s c) = c := by
  obtain ⟨x,y⟩ := c
  cases s <;> simp [vertex,tip,bond,coord,site,lo,hi,offset,rising,Prod.ext_iff]
  all_goals split <;> simp <;> try omega

theorem from_site (s : Rotor) (e : Edge) : bond s (site s e) = e := by
  obtain ⟨⟨x,y⟩,t⟩ := e
  cases s <;> cases t <;>
    simp [bond,site,vertex,lo,offset,rising,coord,Prod.ext_iff]
  all_goals split <;> simp <;> try omega

def openBond (s r : Rotor) : Bool := decide (r = s)
def field (s : Rotor) (r : Cell → Rotor) (e : Edge) := openBond s (r (site s e))

theorem connected {s : Rotor} {r : Cell → Rotor} {a z : Cell} (h : Joined s r a z) :
    Reach (field s r) (coord s a) (coord s z) ∧ (z = a ∨ vertex s (coord s z) = z) := by
  induction h with
  | here => exact ⟨.refl,.inl rfl⟩
  | @step u w c _ op link' ih =>
    obtain ⟨hl,hh,hs⟩ := corners s c
    have yes : field s r (bond s c) = true := by simp [field,hs,op,openBond]
    rcases link' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨.step ih.1 yes (.inl ⟨?_,?_⟩),.inr ?_⟩
      · rw [← hl,left_inv]
      · rw [← hh,left_inv]
      · rw [← hh,left_inv]
    · refine ⟨.step ih.1 yes (.inr ⟨?_,?_⟩),.inr ?_⟩
      · rw [← hl,left_inv]
      · rw [← hh,left_inv]
      · rw [← hl,left_inv]

theorem clusters {s : Rotor} {r : Cell → Rotor}
    (h : ∀ a, {z | Reach (field s r) a z}.Finite) : FiniteClusters s r := by
  intro a
  let f := h (coord s a)
  refine ⟨a :: f.toFinset.toList.map (vertex s),fun z hz => ?_⟩
  obtain ⟨b,eq⟩ := connected hz
  apply List.mem_cons.mpr
  exact eq.imp_right fun e => List.mem_map.mpr
    ⟨coord s z,Finset.mem_toList.mpr (f.mem_toFinset.mpr b),e⟩

theorem field_law (s : Rotor) (v : Word) :
    (plane v).map (field s) = Measure.infinitePi (fun _ : Edge => (mass v).map (openBond s)) := by
  let f := fun r : Cell → Rotor => fun e => r (site s e)
  let g := fun r : Edge → Rotor => fun e => openBond s (r e)
  have mf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have mo : Measurable (openBond s) := Measurable.of_discrete
  have mg : Measurable g := Measurable.of_eval fun e => mo.comp (measurable_pi_apply e)
  have mf' : (plane v).map f = Measure.infinitePi (fun _ : Edge => mass v) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell => mass v)
      (f := site s) (Function.LeftInverse.injective (from_site s))
  change (plane v).map (g ∘ f) = _
  rw [← Measure.map_map mg mf,mf']
  exact Measure.infinitePi_map_pi (fun _ : Edge => mass v) (f := fun _ => openBond s)
    (fun _ => mo)

theorem reduce_to_grid (input : Nonpercolation) (v : Word) : Harris v := by
  intro s small
  let t : Rotor := if s = .left then .right else .left
  have mo : Measurable (openBond s) := Measurable.of_discrete
  have low : ((mass v).map (openBond s)) {true} ≤ ((mass v).map (openBond s)) {false} := by
    have p : (openBond s) ⁻¹' {true} = {s} := by ext r; simp [openBond]
    have q : (openBond s) ⁻¹' {false} = {t} := by
      ext r; cases r <;> cases s <;> simp [t,openBond]
    rw [Measure.map_apply mo (measurableSet_singleton _),
      Measure.map_apply mo (measurableSet_singleton _),p,q]
    exact small t
  have h := input _ low
  rw [← field_law] at h
  have m : Measurable (field s) := Measurable.of_eval fun e => mo.comp (measurable_pi_apply _)
  exact (ae_of_ae_map m.aemeasurable h).mono (fun _ hb => clusters hb)

theorem recurrence_on_grid (input : Nonpercolation) {v : Word} (V : Both v)
    {a : ℕ} (ha : a < size v) : ∀ᵐ p ∂physicalLaw V a, Recurrent p :=
  via_clusters V a ha (fun _ => reduce_to_grid input v)

end
end TurmiteLean.Redraw.Probability.Square
