import MirrorProbability.Mean

/-! Work with undirected pairings labelled by the turn on vertical entry.
Sum the two checkerboard phases so that shifts by one row or column preserve
the measure even at non-fair bias. The finite sum need not be normalised. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

namespace Strip

def liftRow (x : Tiles) : Tiles := fun c => x (c.1,c.2+1)

def paint (b : Bool) (x : Tiles) : Tiles :=
  fun c => if b then other (directed x c) else directed x c

theorem paint_meas (b : Bool) : Measurable (paint b) := by
  apply Measurable.of_eval
  intro c
  let f : Rotor → Rotor := fun r => paint b (fun _ => r) c
  exact (show Measurable f from Measurable.of_discrete).comp (measurable_pi_apply c)

def mix (v : Word) := (plane v).map (paint false) + (plane v).map (paint true)

instance mix_finite (v : Word) : IsFiniteMeasure (mix v) := by unfold mix; infer_instance

theorem reindex (v : Word) (f : Cell → Cell) (inj : Function.Injective f) :
    MeasurePreserving (fun x : Tiles => fun c => x (f c)) (plane v) (plane v) :=
  ⟨Measurable.of_eval fun c => measurable_pi_apply (f c),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell => mass v) inj⟩

theorem switches (v : Word) (f : Cell → Cell) (inj : Function.Injective f)
    (opp : ∀ c, ((f c).1+(f c).2)%2 ≠ (c.1+c.2)%2) :
    MeasurePreserving (fun x : Tiles => fun c => x (f c)) (mix v) (mix v) := by
  let T := fun x : Tiles => fun c => x (f c)
  have h := reindex v f inj
  have eq (b : Bool) : T ∘ paint b = paint (!b) ∘ T := by
    funext x c
    have p := opp c
    have a : ((f c).1+(f c).2)%2 = 0 ↔ (c.1+c.2)%2 ≠ 0 := by omega
    cases b <;> simp only [Function.comp_apply,T,paint,directed,a] <;>
      by_cases e : (c.1+c.2)%2 = 0 <;> simp [e,other_other]
  have m (b : Bool) : ((plane v).map (paint b)).map T = (plane v).map (paint (!b)) := by
    rw [Measure.map_map h.measurable (paint_meas b), eq,
      ← Measure.map_map (paint_meas _) h.measurable,h.map_eq]
  refine ⟨h.measurable,?_⟩
  unfold mix
  rw [Measure.map_add _ _ h.measurable,m false,m true,add_comm]
  rfl

theorem up_mp (v : Word) : MeasurePreserving liftRow (mix v) (mix v) :=
  switches v (fun c => (c.1,c.2+1)) (by rintro ⟨a,b⟩ ⟨c,d⟩;simp)
    (by intro c;dsimp;omega)

theorem shift_mp (v : Word) (k : ℤ) : MeasurePreserving (shift k) (mix v) (mix v) := by
  have odd (j : ℤ) (hj : j%2 = 1) : MeasurePreserving (shift j) (mix v) (mix v) :=
    switches v (move j) (by rintro ⟨a,b⟩ ⟨c,d⟩;simp [move])
      (by intro c;unfold move;dsimp;omega)
  by_cases m : k%2 = 1
  · exact odd k m
  have e : shift k = shift (k-1) ∘ shift 1 := by
    funext x c
    simp [shift,move,add_assoc]
  rw [e]
  exact (odd (k-1) (by omega)).comp (odd 1 (by decide))

/-- Replace the value at a single site by that of an independent copy. -/
def graft (c : Cell) (z : Tiles × Tiles) : Tiles :=
  fun a => if a = c then z.2 a else z.1 a

theorem graft_mp (v : Word) (c : Cell) :
    MeasurePreserving (graft c) ((plane v).prod (plane v)) (plane v) := by
  let pair := fun x : Bool → Tiles => (x false,x true)
  have mp : Measurable pair := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have mg : Measurable (graft c) := by
    apply Measurable.of_eval
    intro a
    by_cases h : a = c
    · simpa [graft,h,Function.comp_def] using (measurable_pi_apply (X := fun _ : Cell => Rotor) c).comp
        (measurable_snd (α := Tiles) (β := Tiles))
    · simpa [graft,h,Function.comp_def] using (measurable_pi_apply (X := fun _ : Cell => Rotor) a).comp
        (measurable_fst (α := Tiles) (β := Tiles))
  let Q := MeasurableEquiv.curry Bool Cell Rotor
  let addr := fun a : Cell => (decide (a=c),a)
  let R := fun x : Bool × Cell → Rotor => fun a => x (addr a)
  have eq : (graft c ∘ pair) ∘ Q = R := by
    funext x a
    by_cases t : a = c
    · subst a; simp [R,addr,graft,pair,Q]
    · simp [R,addr,t];simp [graft,pair,t,Q]
  have cp : (Measure.infinitePi (fun _ : Bool × Cell => mass v)).map Q =
      Measure.infinitePi (fun _ : Bool => plane v) :=
    Measure.infinitePi_map_curry (fun _ : Bool => fun _ : Cell => mass v)
  have pp : (Measure.infinitePi (fun _ : Bool => plane v)).map pair =
      (plane v).prod (plane v) :=
    Measure.infinitePi_map_eval_prod (P := fun _ : Bool => plane v)
      (show false ≠ true by decide)
  refine ⟨mg,?_⟩
  rw [← pp, Measure.map_map mg mp,← cp,Measure.map_map (mg.comp mp) Q.measurable,eq]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Bool × Cell => mass v)
    (f := addr) (by intro a b h;exact congrArg Prod.snd h)

theorem change_one {v : Word} (V : Both v) {P : Tiles → Prop} (h : ∀ᵐ x ∂plane v, P x)
    (c : Cell) : ∀ᵐ x ∂plane v, ∀ r, P (Function.update x c r) := by
  have g := (graft_mp v c).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod g] with x hx
  intro r
  have pos : plane v {y | y c = r} ≠ 0 := by
    have e := (measurePreserving_eval_infinitePi (fun _ : Cell => mass v) c).measure_preimage
      (measurableSet_singleton r).nullMeasurableSet
    exact e.trans_ne (mass_pos V r).ne'
  by_contra no
  apply pos
  refine measure_mono_null ?_ (ae_iff.mp hx)
  intro y hy good
  have eq : graft c (x,y) = Function.update x c r := by
    change y c = r at hy
    funext a
    by_cases t : a = c <;> simp [graft,t,hy]
  exact no (eq ▸ good)

def Robust (P : Tiles → Prop) (x : Tiles) :=
  ∀ S : List Cell, ∀ y : Tiles, (∀ c, c ∉ S → y c = x c) → P y

theorem robust_plane {v : Word} (V : Both v) {P : Tiles → Prop} (h : ∀ᵐ x ∂plane v, P x) :
    ∀ᵐ x ∂plane v, Robust P x := by
  apply ae_all_iff.mpr
  intro S
  induction S with
  | nil =>
    filter_upwards [h] with x hx
    intro y e
    exact (show y = x by funext c;exact e c (by simp)) ▸ hx
  | cons c S ih =>
    filter_upwards [change_one V ih c] with x hx
    intro y e
    apply hx (y c) y
    intro d hd
    by_cases t : d = c
    · simp [t]
    · rw [Function.update_of_ne t,e d (by simp [t,hd])]

theorem paint_inv (b : Bool) (x : Tiles) : paint b (paint b x) = x := by
  funext c
  cases b <;> simp [paint,directed] <;> split <;> simp [other_other]

theorem robust_paint {v : Word} (V : Both v) {P : Tiles → Prop} (h : ∀ᵐ x ∂mix v, P x)
    (b : Bool) : ∀ᵐ x ∂plane v, Robust P (paint b x) := by
  have first : ∀ᵐ x ∂plane v, P (paint b x) := by
    apply ae_of_ae_map (paint_meas b).aemeasurable
    rcases ae_add_measure_iff.mp h with ⟨l,r⟩
    cases b
    · exact l
    · exact r
  filter_upwards [robust_plane V first] with x hx
  intro S y e
  have k := hx S (paint b y) (by
    intro c hc
    have eq : paint b y c = paint b (paint b x) c := by
      have p := e c hc
      unfold paint directed at *
      rw [p]
    rw [eq,paint_inv])
  simpa only [paint_inv] using k

end Strip

end
end TurmiteLean.Redraw.Probability.Ports
