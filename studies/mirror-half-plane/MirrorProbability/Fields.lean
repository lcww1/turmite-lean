import MirrorProbability.Addresses
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical
variable {v : Word} (V : Both v) (a : ℕ)

/-- A pair is untouched precisely until its first query. -/
def virgin (s : Frame) (c : Cell) := s.hits c = 0 ∧ s.hits (mirror c) = 0

def plan (v : Word) (s : Frame) (r : Cell → Rotor) (c : Cell) : Rotor :=
  if virgin s c then (tag v (s.opening c)).getD (r (upper c))
  else letters v s.opening c

theorem virgin_mirror (s : Frame) (c : Cell) : virgin s (mirror c) ↔ virgin s c := by
  simp [virgin,mirror_twice,and_comm]

theorem plan_symm (s : Frame) (H : Symm s.opening) (r : Cell → Rotor) (c : Cell) :
    plan v s r (mirror c) = plan v s r c := by
  simp only [plan,virgin_mirror,H c,upper_mirror,letters]

theorem write_letter (z : Rotor) (i : ℕ) :
    letter v ((byTurn V z).pick i / 2) = (tag v i).getD z := by
  by_cases h : i%2 = 0
  · simpa [byTurn,slot,tag,h] using (V z).choose_spec
  · simp [byTurn,slot,tag,h]

theorem head_plan (s : Frame) (r : Cell → Rotor) (z : Rotor)
    (match_at : fresh s → z = r (upper s.pos.1)) :
    letters v (prepare (byTurn V z) s).opening s.pos.1 = plan v s r s.pos.1 := by
  by_cases h : fresh s
  · rw [prepare,ite_eq_left h,letters]
    have u : virgin s s.pos.1 := h
    simp only [patch,ite_eq_left (show pairAt s.pos.1 s.pos.1 from Or.inl rfl),
      write_letter,plan,ite_eq_left u, match_at h]
  · have u : ¬virgin s s.pos.1 := h
    simp [prepare,h,plan,u]

theorem plan_step (s : Frame) (H : Symm s.opening) (r : Cell → Rotor) (z : Rotor)
    (match_at : fresh s → z = r (upper s.pos.1)) :
    plan v (moved v (prepare (byTurn V z) s)) r = plan v s r := by
  let q := prepare (byTurn V z) s
  have qp : q.pos = s.pos := by unfold q prepare; split <;> rfl
  have qh : q.hits = s.hits := by unfold q prepare; split <;> rfl
  have sy : Symm q.opening := by
    intro c
    unfold q prepare
    split
    · simp only [patch,pair_mirror,H c]
    · exact H c
  have atHead : plan v (moved v q) r s.pos.1 = plan v s r s.pos.1 := by
    have hn : ¬ virgin (moved v q) s.pos.1 := by simp [virgin,moved,qp]
    rw [plan,ite_eq_right hn]
    exact head_plan V s r z match_at
  funext c
  change plan v (moved v q) r c = _
  by_cases p : pairAt s.pos.1 c
  · rcases p with h|h
    · rw [h]; exact atHead
    · rw [h,plan_symm _ (show Symm (moved v q).opening from sy),plan_symm _ H]
      exact atHead
  · have ne : c ≠ s.pos.1 := fun e => p (.inl e)
    have nm : mirror c ≠ s.pos.1 := fun e => p (.inr (by rw [← e,mirror_twice]))
    have old : q.opening c = s.opening c := by
      unfold q prepare
      split
      · simp [patch,p]
      · rfl
    have e : virgin (moved v q) c ↔ virgin s c := by
      simp only [virgin,moved,qp,qh,ne,nm,ite_false,Nat.add_zero]
    by_cases h : virgin s c
    · rw [plan,ite_eq_left (e.mpr h),plan,ite_eq_left h]
      change (tag v (q.opening c)).getD _ = _
      rw [old]
    · rw [plan,ite_eq_right (mt e.mp h),plan,ite_eq_right h]
      change letter v (q.opening c/2) = _
      rw [old]
      rfl

def layer (y : Fields) (k : ℕ) (c : Cell) := y (k,c)
def state (y : Fields) (t : ℕ) := frame V a ((scan V a).read y) t
def view (y : Fields) (t : ℕ) :=
  plan v (state V a y t) (layer y (epoch V a ((scan V a).read y) t))

theorem stable (ha : a < size v) (y : Fields) (t : ℕ) :
    (state V a y (t+1)).pos = next (view V a y t) (state V a y t).pos ∧
    ((state V a y (t+1)).pos ≠ home → view V a y (t+1) = view V a y t) := by
  let x := (scan V a).read y
  let r := layer y (epoch V a x t)
  let s := frame V a x t
  let z := x (count V a x t)
  have G : Good v s := walk_good (fun i => byTurn V (x i)) ha t
  have m : fresh s → z = r (upper s.pos.1) := reveal V a y t
  constructor
  · have eq : (tick (byTurn V z) s).pos = (moved v (prepare (byTurn V z) s)).pos := by
      unfold tick finish
      split <;> simp_all [beginLap]
    change (tick (byTurn V z) s).pos = next (plan v s r) s.pos
    rw [eq,moved_pos (prepare_good G _)]
    have pp : (prepare (byTurn V z) s).pos = s.pos := by unfold prepare; split <;> rfl
    simp only [next,pp,head_plan V s r z m]
  · intro h
    change (frame V a x (t+1)).pos ≠ home at h
    unfold view state
    rw [epoch.eq_2,ite_eq_right h, no_reset V a x t h]
    exact plan_step V s G.sym r z m

theorem limited (ha : a < size v) (D : ℕ → Draw v) (t : ℕ) :
    ∃ S : List Cell, ∀ c, c ∉ S →
      (walk D a t).1.opening c = a ∧ (walk D a t).1.hits c = 0 := by
  induction t with
  | zero => exact ⟨[],fun _ _ => ⟨rfl,rfl⟩⟩
  | succ t ih =>
    obtain ⟨S,h⟩ := ih
    let s := (walk D a t).1
    refine ⟨s.pos.1 :: mirror s.pos.1 :: S,?_⟩
    intro c hc
    simp only [List.mem_cons,not_or] at hc
    have u := h c hc.2.2
    let q := prepare (D (walk D a t).2) s
    have old : q.opening c = a ∧ q.hits c = 0 ∧ q.pos = s.pos := by
      unfold q prepare
      split
      · have n : ¬pairAt s.pos.1 c := fun e => e.elim hc.1 hc.2.1
        simp only [patch,ite_eq_right n]
        exact ⟨u.1,u.2,trivial⟩
      · exact ⟨u.1,u.2,rfl⟩
    change (finish v (moved v q)).opening c = a ∧ (finish v (moved v q)).hits c = 0
    unfold finish
    split
    · rename_i e
      unfold size at ha
      simp [beginLap,visible,moved,old.1,old.2.1,old.2.2,hc.1,size,Nat.mod_eq_of_lt ha]
    · simp [moved,old.1,old.2.1,old.2.2,hc.1]

end
end TurmiteLean.Redraw.Probability
