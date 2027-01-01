import Locks.Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

abbrev Stat := (Mask → ℝ) → ℝ
def Fair (v : Word) (T : Stat) := (∀ f, UnitF f → T f ∈ Icc (0:ℝ) 1) ∧
  ∀ (α : Type) (s : Finset α) (f : α → Mask → ℝ) (a : α → ℝ)
    (g h : Mask → ℝ) (b c : ℝ), (∀ i, UnitF (f i)) → UnitF g → UnitF h →
    (∀ u, AnyKey v u → (∑ i ∈ s, a i * f i u) + b * g u ≤ c * h u) →
    (∑ i ∈ s, a i * T (f i)) + b * T g ≤ c * T h

def flat (V : Both v) (T : Stat) :=
  ∀ x D, T (P V (cp x D)) ≤ T (cp x D)

theorem integralFair {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : α → Mask} (m : Measurable F) (k : ∀ᵐ i ∂μ, AnyKey v (F i)) :
    Fair v (fun f => ∫ i, f (F i) ∂μ) := by
  have int (f : Mask → ℝ) (h : UnitF f) : Integrable (fun i => f (F i)) μ :=
    real_int ((measurable_of_countable f).comp m) (fun i => small h _)
  refine ⟨fun f h => int01 ((measurable_of_countable f).comp m) (fun i => h _),?_⟩
  intro β s f a g h b c hf hg hh le
  simp only
  simp_rw [← integral_const_mul]
  have I (j) (_ : j ∈ s) := (int _ (hf j)).const_mul (a j)
  rw [← integral_finsetSum s I,← integral_add (integrable_finsetSum _ I) ((int g hg).const_mul b)]
  exact integral_mono_ae ((integrable_finsetSum _ I).add ((int g hg).const_mul b))
    ((int h hh).const_mul c) (k.mono fun i t => le _ t)

theorem limitFair {A : ℕ → Stat} (a : ∀ᶠ n in atTop, Fair v (A n)) (U : Ultrafilter ℕ)
    (u : (U : Filter ℕ) ≤ atTop) : ∃ T, Fair v T ∧
      ∀ f, UnitF f → Tendsto (fun n => A n f) (U : Filter ℕ) (𝓝 (T f)) := by
  have ex (f : Mask → ℝ) : ∃ t : ℝ, UnitF f → Tendsto (fun n => A n f) (U : Filter ℕ) (𝓝 t) := by
    by_cases h : UnitF f
    · obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => A n f))
        (show Icc (0:ℝ) 1 ∈ U.map (fun n => A n f) from
          (a.filter_mono u).mono fun n k => k.1 _ h)
      rw [Ultrafilter.coe_map] at ht
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun t => (h t).elim⟩
  choose T L using ex
  refine ⟨T,⟨fun f h => isClosed_Icc.mem_of_tendsto (L f h)
    ((a.filter_mono u).mono fun n k => k.1 _ h),?_⟩,L⟩
  intro α s f w g h b c hf hg hh le
  exact le_of_tendsto_of_tendsto
    ((tendsto_finsetSum s fun i _ => (L (f i) (hf i)).const_mul (w i)).add ((L g hg).const_mul b))
    ((L h hh).const_mul c)
    ((a.filter_mono u).mono fun n k => k.2 _ s f w g h b c hf hg hh le)

def point (T : Stat) (x : Mask) : ℝ := ⨅ D, T (cp x D)
theorem pb {T : Stat} (h : Fair v T) (x D : Mask) :
    0 ≤ point T x ∧ point T x ≤ T (cp x D) :=
  ⟨le_ciInf (fun d => (h.1 _ (cp01 x d)).1),ciInf_le ⟨0,by
    rintro _ ⟨d,rfl⟩;exact (h.1 _ (cp01 x d)).1⟩ D⟩

theorem supported {T : Stat} (h : Fair v T) {x} (p : 0 < point T x) :
    AnyKey v x ∧ (fits x).Nonempty := by
  have ex (D : Mask) : ∃ y, y ∈ near x (x ∪ D) ∧ weight v y ≠ 0 ∧ ∃ l, Key y l := by
    by_contra bad
    let f := cp x (x ∪ D)
    have t := h.2 ℕ ∅ (fun _ => f) (fun _ => 0) f f 1 0 (fun _ => cp01 _ _)
      (cp01 _ _) (cp01 _ _) (fun u k => by
        have ne : u ∉ near x (x ∪ D) := fun a => bad ⟨u,a,k⟩
        simp [f,cp,ne])
    simp only [Finset.sum_empty,zero_add,one_mul,zero_mul] at t
    exact (p.trans_le ((pb h _ _).2.trans t)).false
  choose y m w l e using ex
  have sub (D) : x ⊆ y D := fun _ i => (m D _ (Finset.mem_union_left _ i)).mpr i
  have fit (D) : (fits (y D)).Nonempty := nonempty_of_measure_ne_zero (w D)
  obtain ⟨g,b⟩ := fit ∅
  have bx : g ∈ fits x := fun d hd => b d (sub ∅ hd)
  have pos : weight v x ≠ 0 := fun z => w ∅ (le_bot_iff.mp
    ((measure_mono (show fits (y ∅) ⊆ fits x from fun _ a _ i => a _ (sub ∅ i))).trans z.le))
  let U : Ultrafilter Mask := Ultrafilter.of atTop
  have bits (p : Position) : ∃ j : Fin 2, ∀ᶠ D in (U : Filter Mask), l D p%2 = j.val :=
    (Ultrafilter.eventually_exists_iff (f := U) (P := fun j : Fin 2 => fun D => l D p%2 = j.val)).mp
      (Eventually.of_forall fun D => ⟨⟨_,Nat.mod_lt _ (by decide : 0 < 2)⟩,rfl⟩)
  choose L H using bits
  refine ⟨⟨pos,fun p => (L p).val,⟨fun d i => (e ∅).1 d (sub ∅ i),?_⟩⟩,g,bx⟩
  intro r ar p hp top
  have st : ∀ᶠ D in (U : Filter Mask), bothSides p.1 ⊆ D :=
    (eventually_ge_atTop (bothSides p.1)).filter_mono (Ultrafilter.of_le atTop)
  obtain ⟨D,hd,o,i,j⟩ := (st.and ((H (next r p)).and ((H p).and (H (EvenDilation.flip p))))).exists
  obtain ⟨f,a⟩ := fit D
  have A := (e D).2 _ (forced a r) p hp top
  have f0 := close_force (m D) (hd.trans (Finset.subset_union_right)) ar a r
  have eq : force (y D) f r p.1 = r p.1 := by
    rw [← f0]
    unfold force weave
    split
    all_goals rfl
  have same : next (force (y D) f r) p = next r p := by simp [next,eq]
  rw [same,eq,m D _ (Finset.mem_union_right _ (hd (both_mem _ _))),o,i,j] at A
  simpa only [Nat.mod_eq_of_lt (L _).isLt] using A

end
end TurmiteLean.Redraw.Probability.Locks
