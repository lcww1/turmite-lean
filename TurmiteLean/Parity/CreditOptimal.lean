import TurmiteLean.Parity.CreditBudget

/-! Sharpness with only the class histograms. The extremal centre
tests constructed here are Boolean schedules, with no assertion that
the walk can realise such schedules. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

private theorem one (s : Test) (l : List Nat) (nd : l.Nodup) (k : Nat) (le : k ≤ l.length) :
    ∃ f : Test, (l.filter f).length = k ∧
      (l.filter (joint s f)).length = k - (l.filter fun i => !s i).length := by
  induction l generalizing k with
  | nil => exact ⟨fun _ => false,by simp_all⟩
  | cons i l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have skip : (l.filter fun i => !s i).length ≤ l.length := List.length_filter_le _ _
    rw [List.length_cons] at le
    -- Take the head if it is free of a supplier, or all positions
    -- are needed. In either case leave enough room in the tail.
    let use := decide (0 < k ∧ (s i = false ∨ k = l.length+1))
    have fits : k-use.toNat ≤ l.length := by
      unfold use
      by_cases h : k = l.length+1
      · simp [h]
      · omega
    obtain ⟨f,hf,hj⟩ := ih tail _ fits
    let g : Test := fun j => if j=i then use else f j
    have eq (j : Nat) (mem : j ∈ l) : g j = f j := by
      have ne : j ≠ i := fun h => absent (h ▸ mem)
      simp [g,ne]
    have a : l.filter g = l.filter f := List.filter_congr eq
    have b : l.filter (joint s g) = l.filter (joint s f) :=
      List.filter_congr fun j h => by simp only [joint,eq j h]
    refine ⟨g,?_⟩
    have top : g i = use := by simp [g]
    rw [List.filter_cons,List.filter_cons,List.filter_cons,a,b]
    have j : joint s g i = (s i && use) := by rw [joint,top]
    rw [j,top]
    by_cases h : 0 < k <;> by_cases m : k = l.length+1 <;> cases e : s i <;>
      simp [use,e,h,m] at hf hj ⊢ <;> first | exact ⟨hf,by omega⟩ | omega

private theorem many (s b : Test) (bins : List (List Nat)) (nd : bins.flatten.Nodup) :
    ∃ f : Test, (∀ l ∈ bins, (l.filter f).length = (l.filter b).length) ∧
      (bins.flatten.filter (joint s f)).length = forced s b bins := by
  induction bins with
  | nil => exact ⟨b,by simp [forced]⟩
  | cons l bins ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨clean,tail,apart⟩ := List.nodup_append.mp nd
    obtain ⟨f,counts,exactly⟩ := one s l clean _ (List.length_filter_le b l)
    obtain ⟨g,rest,total⟩ := ih tail
    let p : Test := fun i => if i ∈ l then f i else g i
    have left (i : Nat) (h : i ∈ l) : p i = f i := by simp [p,h]
    have right (i : Nat) (h : i ∈ bins.flatten) : p i = g i := by
      have out : i ∉ l := fun a => apart i a i h rfl
      simp [p,out]
    refine ⟨p,?_,?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl|inside
      · rw [List.filter_congr left,counts]
      · have agreement : r.filter p = r.filter g :=
          List.filter_congr fun i hi => right i (List.mem_flatten.mpr ⟨r,inside,hi⟩)
        rw [agreement,rest _ inside]
    · have a : l.filter (joint s p) = l.filter (joint s f) :=
        List.filter_congr fun i hi => by simp only [joint,left i hi]
      have d : bins.flatten.filter (joint s p) = bins.flatten.filter (joint s g) :=
        List.filter_congr fun i hi => by simp only [joint,right i hi]
      rw [List.flatten_cons,List.filter_append,List.length_append,a,d,exactly,total]
      rfl

/-- No larger bound holds for every Boolean schedule with these
marginals, even if the supplier laps themselves are known exactly.
Simultaneous attainment uses independence of the destination columns
in the relaxation. Geometry imposes additional restrictions. -/
theorem optimal (s : Test) (b : Cell → Test) (bins : List (List Nat))
    (nd : bins.flatten.Nodup) :
    ∃ f : Cell → Test, (∀ z, ∀ l ∈ bins, (l.filter (f z)).length = (l.filter (b z)).length) ∧
      ∀ zs, mass 3 zs (hits s f bins) = floor3 s b bins zs := by
  let f := fun z => Classical.choose (many s (b z) bins nd)
  have h (z : Cell) := Classical.choose_spec (many s (b z) bins nd)
  refine ⟨f,fun z => (h z).1,fun zs => ?_⟩
  unfold mass floor3
  congr 1
  exact List.map_congr_left fun z _ => congrArg (min 3) (h z).2

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
