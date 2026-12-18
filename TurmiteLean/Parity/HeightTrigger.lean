import TurmiteLean.Parity.HeightGrowth
import TurmiteLean.Parity.PeakPending

/-! Exact test for an increase of the height sum when each prefix
uses its own line populations. A potential extra unit needs a waiting
outward pair at this very source and an outward exit now. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

variable (start : SymbolField)

private theorem one_sign (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p : List Event) (x : Cell) (d : Side) (v : Int) :
    tally v start S k (p++[(x,d)]) = tally v start S k p +
      if x ∈ S ∧ siteLine x = k ∧ Peak.pending (start x) (exits x p) = some v ∧
        directionSign d = v then 1 else 0 := by
  let m := Peak.meets v (Peak.pending (start x) (exits x p)) [d]
  have sum (xs : List Cell) :
      (xs.map (fun c => aligned v (start c) (exits c (p++[(x,d)])))).sum =
      (xs.map (fun c => aligned v (start c) (exits c p))).sum + xs.count x * m := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
      by_cases eq : y = x
      · subst y
        rw [show exits x (p++[(x,d)]) = exits x p ++ [d] by simp [exits],
          Peak.first_exit v _ _ _ (by simp),ite_eq_left rfl,Nat.add_mul,Nat.one_mul]
        unfold m
        omega
      · simp [exits,eq,Ne.symm eq,Nat.add_assoc]
  unfold tally
  have clean : (S.filter (fun c => siteLine c == k)).Nodup := nd.filter _
  rw [sum,clean.count]
  simp [m,Peak.meets]
  split <;> split <;> simp_all

theorem score_trigger (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p : List Event) (x : Cell) (d : Side) :
    let f := Peak.score start S k
    (f p < f (p++[(x,d)]) ↔
      x ∈ S ∧ siteLine x = k ∧
      Peak.pending (start x) (exits x p) = some (outsideSign k) ∧ directionSign d = outsideSign k) ∧
    f (p++[(x,d)]) ≤ f p + 1 := by
  dsimp only [Peak.score]
  rw [tally_score,tally_score,one_sign start S nd,one_sign start S nd]
  cases pol : toward k <;>
    simp only [orient,outsideSign,pol,Bool.false_eq_true,ite_true,ite_false] <;>
    (repeat' split) <;> simp_all <;> omega

private theorem increase_line (S : List Cell) (ks : List LineKey) (p : List Event) (e : Event) :
    U start S ks p < U start S ks (p++[e]) ↔
      ∃ k ∈ ks, (swing start S k p).height < (swing start S k (p++[e])).height := by
  induction ks with
  | nil => simp [U]
  | cons k ks ih =>
    have a := (progress start S k p [e]).2.1
    have b := (step_total start S ks p e).1
    have splitEx (P : LineKey → Prop) :
        (∃ i ∈ k::ks, P i) ↔ P k ∨ ∃ i ∈ ks, P i := by
      constructor
      · rintro ⟨i,m,h⟩
        rcases List.mem_cons.mp m with h'|h'
        · exact Or.inl (h' ▸ h)
        · exact Or.inr ⟨i,h',h⟩
      · rintro (h|⟨i,m,h⟩)
        · exact ⟨k,by simp,h⟩
        · exact ⟨i,List.mem_cons_of_mem _ m,h⟩
    rw [splitEx,← ih]
    simp only [U,List.map_cons,List.sum_cons] at b ⊢
    omega

private theorem already (p : List Event) (x : Cell) (v : Int)
    (ready : Peak.pending (start x) (exits x p) = some v) :
    x ∈ touched p := by
  have pos : exits x p ≠ [] := by
    intro no
    simp [Peak.pending,Peak.leftover,no] at ready
  obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil _ pos
  obtain ⟨⟨y,s⟩,m,eq⟩ := List.mem_filterMap.mp h
  simp at eq
  exact eq.1 ▸ touched_mem p (y,s) m

private theorem same_support (p : List Event) (x : Cell) (d : Side)
    (old : x ∈ touched p) : touched (p++[(x,d)]) = touched p := by
  obtain ⟨X,eq,new⟩ := fresh_suffix p [(x,d)]
  cases X with
  | nil => simpa using eq
  | cons y ys =>
    have mem : y ∈ touched (p++[(x,d)]) := by rw [eq]; simp
    have h : y ∈ touched p ∨ y = x := by simpa [touched] using mem
    have inP : y ∈ touched p := h.elim id (fun same => same.symm ▸ old)
    exact False.elim (new y (by simp) inP)

def ready (S : List Cell) (k : LineKey) (p : List Event) (x : Cell) (d : Side) :=
  siteLine x = k ∧ landing (x,d) < 512 ∧
  Peak.pending (start x) (exits x p) = some (outsideSign k) ∧
  directionSign d = outsideSign k ∧
  price start S k p + ((swing start S k p).height : Int) ≤ Peak.score start S k p

private theorem rise_line (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p : List Event) (x : Cell) (d : Side) :
    (swing start S k p).height < (swing start S k (p++[(x,d)])).height ↔
      x ∈ S ∧ ready start S k p x d := by
  have ⟨eq,one⟩ := score_trigger start S nd k p x d
  rw [next_swing]
  simp only [Swing.next,decide_eq_true_eq,room,gain,ready,price]
  split
  next h =>
    have ⟨mem,line,pending,dir⟩ := eq.mp h.2
    simp only [mem,line,pending,dir,h.1,true_and]
    omega
  next no =>
    constructor
    · intro bad; omega
    · rintro ⟨m,kx,near,pending,dir,_⟩
      exact False.elim (no ⟨near,eq.mpr ⟨m,kx,pending,dir⟩⟩)

/-- A width earned on this very step cannot create a new record. An
increase occurs exactly on the stated old-site trigger. No hypothesis
that the line score is below its historical central high is needed. -/
theorem trigger (ks : List LineKey) (p : List Event) (x : Cell) (d : Side) :
    U start (touched p) ks p <
      U start (touched (p++[(x,d)])) ks (p++[(x,d)]) ↔
      ∃ k ∈ ks, ready start (touched p) k p x d := by
  have oldCost (keys : List LineKey) :
      U start (touched (p++[(x,d)])) keys p ≤ U start (touched p) keys p := by
    induction keys with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      simp only [U,List.map_cons,List.sum_cons] at ih ⊢
      exact Nat.add_le_add (growth_discount start i p [(x,d)]).1 ih
  constructor
  · intro up
    obtain ⟨k,m,h⟩ := (increase_line start _ ks p (x,d)).mp
      (Nat.lt_of_le_of_lt (oldCost ks) up)
    have hp := ((rise_line start (touched (p++[(x,d)])) (distinct_keys _) k p x d).mp h).2
    have old := already start p x _ hp.2.2.1
    rw [same_support p x d old] at hp
    exact ⟨k,m,hp⟩
  · rintro ⟨k,m,h⟩
    have old := already start p x _ h.2.2.1
    rw [same_support p x d old]
    exact (increase_line start _ ks p (x,d)).mpr
      ⟨k,m,(rise_line start _ (distinct_keys _) k p x d).mpr ⟨old,h⟩⟩

/-- At the first violation the previous departure set is unchanged,
and the failing event itself identifies the line and the pending pair. -/
theorem first_failure (ks : List LineKey) (p : List Event) (x : Cell) (d : Side)
    (prev : U start (touched p) ks p * U start (touched p) ks p ≤ 30*(touched p).length)
    (bad : let t := p++[(x,d)]
           30*(touched t).length < U start (touched t) ks t * U start (touched t) ks t) :
    touched (p++[(x,d)]) = touched p ∧
      ∃ k ∈ ks, ready start (touched p) k p x d := by
  have h := (trigger start ks p x d).mp (by
    apply Nat.lt_of_not_ge
    intro le
    have := Nat.mul_le_mul le le
    have size := size_mono p [(x,d)]
    dsimp only at bad
    omega)
  obtain ⟨k,m,yes⟩ := h
  exact ⟨same_support p x d (already start p x _ yes.2.2.1),k,m,yes⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
