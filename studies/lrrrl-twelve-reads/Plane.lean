import Twelve
namespace Twelve
open Miller Miller.Dir

/-- Physical time t+1 is used to avoid a fictitious read at time -1. -/
def Frequent (p : Nat → Pt) (z : Pt) := ∀ k, ∃ t, k ≤ t ∧ p (t+1) = z
def Leaves (p : Nat → Pt) := ∀ z, ∃ k, ∀ t, k ≤ t → p (t+1) ≠ z
def height (z : Pt) := z.1 + z.2
def horiz : Dir → Bool | e | w => true | _ => false

structure Physical where
  p : Nat → Pt
  incoming : Nat → Dir
  left : Nat → Bool
  advance : ∀ t, p (t+1) = step (p t) (incoming t)
  turn : ∀ t, incoming (t+1) =
    if left t then ccw (incoming t) else cw (incoming t)
  /-- Total read index starting at the site's initial phase. Index t for
      this counter is just before reading p(t+1). -/
  index : Nat → Pt → Nat
  bump : ∀ t z, index (t+1) z = index t z + (if p (t+1) = z then 1 else 0)
  rule : ∀ t, left t = decide (index t (p (t+1)) % 5 = 0 ∨ index t (p (t+1)) % 5 = 4)

namespace Physical
variable (s : Physical)

/-- From any time k there is a next read of the recurrent site, and the
    site's index cannot change before this read. -/
theorem nextRead (z : Pt) (hz : Frequent s.p z) (k : Nat) :
    ∃ t, k ≤ t ∧ s.p (t+1) = z ∧ s.index t z = s.index k z := by
  obtain ⟨u,b,a⟩ := hz k
  have hit (n k : Nat) (h : k ≤ u) (r : u ≤ k+n) :
      ∃ t, k ≤ t ∧ s.p (t+1) = z ∧ s.index t z = s.index k z := by
    induction n generalizing k with
    | zero =>
      have : k = u := by omega
      exact ⟨u,h,a,by rw [this]⟩
    | succ n ih =>
      by_cases e : s.p (k+1) = z
      · exact ⟨k,by omega,e,rfl⟩
      have ne : k ≠ u := fun q => e (q.symm ▸ a)
      obtain ⟨t,l,p,v⟩ := ih (k+1) (by omega) (by omega)
      exact ⟨t,by omega,p,by simpa [s.bump k z,e] using v⟩
  exact hit (u-k) k b (by omega)

theorem letters (z : Pt) (hz : Frequent s.p z) (l : Bool) (k : Nat) :
    ∃ t, k ≤ t ∧ s.p (t+1) = z ∧ s.left t = l := by
  have every (n : Nat) :
      ∃ t, k ≤ t ∧ s.p (t+1) = z ∧ s.index t z = s.index k z + n := by
    induction n with
    | zero => exact s.nextRead z hz k
    | succ n ih =>
      obtain ⟨u,b,a,c⟩ := ih
      obtain ⟨t,d,e,f⟩ := s.nextRead z hz (u+1)
      simp only [s.bump u z,a,↓reduceIte,c] at f
      exact ⟨t,by omega,e,f⟩
  obtain ⟨t,b,p,c⟩ := every ((if l then 5 else 6) - (s.index k z)%5)
  refine ⟨t,b,p,?_⟩
  rw [s.rule,p,c]
  cases l <;> simp <;> omega

def parity (z : Pt) (a : Dir) := (height z + (if horiz a then 1 else 0)) % 2

theorem invariant (t : Nat) :
    parity (s.p (t+1)) (s.incoming t) = parity (s.p 1) (s.incoming 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih, s.advance (t+1),s.turn]
    generalize s.incoming t = a
    cases a <;> cases s.left t <;> simp [parity,height,horiz,ccw,cw,back,step] <;> omega

theorem higher (z : Pt) (hz : Frequent s.p z) :
    Frequent s.p (step z e) ∨ Frequent s.p (step z n) := by
  apply Classical.byContradiction
  intro bad
  have cutoff (x : Pt) (hx : ¬ Frequent s.p x) : ∃ k, ∀ t, k ≤ t → s.p (t+1) ≠ x := by
    apply Classical.byContradiction
    intro no
    apply hx
    intro k
    exact Classical.byContradiction fun h => no ⟨k,fun i a b => h ⟨i,a,b⟩⟩
  obtain ⟨u,hu⟩ := cutoff _ (fun h => bad (.inl h))
  obtain ⟨v,hv⟩ := cutoff _ (fun h => bad (.inr h))
  obtain ⟨i,_,hi⟩ := hz 0
  obtain ⟨t,ht,hp,hl⟩ := s.letters z hz (horiz (s.incoming i)) (u+v+1)
  have p := (s.invariant i).trans (s.invariant t).symm
  rw [hi,hp] at p
  have eq : s.left t = horiz (s.incoming t) := by
    rw [hl]
    unfold parity at p
    generalize horiz (s.incoming i) = a at *
    generalize horiz (s.incoming t) = b at *
    cases a <;> cases b <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega
  have prev : s.p t ≠ step z e ∧ s.p t ≠ step z n := by
    cases t with
    | zero => omega
    | succ j => exact ⟨hu j (by omega),hv j (by omega)⟩
  have next := And.intro (hu (t+1) (by omega)) (hv (t+1) (by omega))
  rw [s.advance (t+1),s.turn,hp,eq] at next
  rw [s.advance] at hp
  rw [← hp] at prev next
  generalize s.incoming t = d at prev next
  cases d <;> simp [step,horiz,cw,ccw,back] at prev next

theorem leaves (h : ∃ B, ∀ z, Frequent s.p z → height z ≤ B) : Leaves s.p := by
  obtain ⟨B,hB⟩ := h
  intro z
  apply Classical.byContradiction
  intro no
  have hz : Frequent s.p z := fun k =>
    Classical.byContradiction fun h => no ⟨k,fun i a b => h ⟨i,a,b⟩⟩
  have go (m : Nat) : ∃ r, Frequent s.p r ∧ height z + m ≤ height r := by
    induction m with
    | zero => exact ⟨z,hz,by omega⟩
    | succ m ih =>
      obtain ⟨r,g,l⟩ := ih
      rcases s.higher r g with a|a
      · exact ⟨_,a,by simp [height,step] at *; omega⟩
      · exact ⟨_,a,by simp [height,step] at *; omega⟩
  obtain ⟨r,g,l⟩ := go (B-height z+1).toNat
  have := hB r g
  omega
end Physical

/-- Ordered sites on reaching five. Once inserted, they never disappear. -/
structure PlaneRun where
  motion : Physical
  paint : Nat
  sites : Nat → List Pt
  twelfth : Nat → Nat
  frames : ∀ t, Frame paint (sites t).length (twelfth t)
  grow : ∀ i j, i ≤ j → ∃ l, sites j = sites i ++ l
  counted : ∀ t z, motion.index 0 z + 5 ≤ motion.index t z → z ∈ sites t
  /-- Starting room and rooms at initially painted sites. -/
  initial : List Pt
  incident : Pt → List Pt
  walk : Leaves motion.p → Miller.Path
  /-- Local first arrival and port uniqueness at every room whose corners
      remain light. No time cutoff or global all-clean tail is assumed. -/
  localRule : ∀ e, let w := walk e
    ∀ i, w.pos i ∉ initial → (∀ t, w.pos i ∉ (sites t).flatMap incident) →
      (∃ j, w.pos j = w.pos i ∧ j ≤ i ∧ w.exit j = cw (w.entry j)) ∧
      w.entry i ≠ w.exit i ∧
      ∀ j, j < i → w.pos j = w.pos i →
        w.entry i ≠ w.entry j ∧ w.entry i ≠ w.exit j ∧
        w.exit i ≠ w.entry j ∧ w.exit i ≠ w.exit j

theorem finiteCover (s : PlaneRun) (m : Nat) (b : ∀ t, (s.sites t).length ≤ m) :
    ∃ L : List Pt, ∀ t, ∀ z ∈ s.sites t, z ∈ L := by
  induction m with
  | zero =>
    refine ⟨[],fun t z h => ?_⟩
    have hl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (b t))
    simp [hl] at h
  | succ m ih =>
    by_cases a : ∀ t, (s.sites t).length ≤ m
    · exact ih a
    obtain ⟨u,hu⟩ := Classical.not_forall.mp a
    refine ⟨s.sites u,fun t z h => ?_⟩
    by_cases c : t ≤ u
    · obtain ⟨l,e⟩ := s.grow t u c
      rw [e]
      exact List.mem_append_left _ h
    obtain ⟨l,e⟩ := s.grow u t (by omega)
    have d := b t
    rw [e,List.length_append] at d
    have q : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [e,q] using h

theorem boundHeight (l : List Pt) : ∃ B, ∀ z ∈ l, height z ≤ B := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max (height x) b,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with eq|m
    · subst z; omega
    have := h z m
    omega

theorem avoidRooms (w : Miller.Path) (l : List Pt) :
    ∃ k, ∀ i, k ≤ i → w.pos i ∉ l := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,g⟩ := w.escape x
    refine ⟨max a b,fun i hi m => ?_⟩
    rcases List.mem_cons.mp m with eq|old
    · exact g i (by omega) eq
    exact h i (by omega) old

theorem planeFive (s : PlaneRun) : Unbounded (fun t => (s.sites t).length) := by
  intro m
  apply Classical.byContradiction
  intro no
  obtain ⟨l,h⟩ := finiteCover s m fun t => Nat.le_of_not_gt fun g => no ⟨t,g⟩
  obtain ⟨B,b⟩ := boundHeight l
  have e : Leaves s.motion.p := by
    apply s.motion.leaves
    refine ⟨B,fun z hz => ?_⟩
    have many (n : Nat) : ∃ t, s.motion.index 0 z + n ≤ s.motion.index t z := by
      induction n with
      | zero => exact ⟨0,by omega⟩
      | succ n ih =>
        obtain ⟨k,hk⟩ := ih
        obtain ⟨t,_,v,d⟩ := s.motion.nextRead z hz k
        refine ⟨t+1,?_⟩
        simp only [s.motion.bump t z,v,↓reduceIte,d]
        omega
    obtain ⟨t,g⟩ := many 5
    exact b z (h t z (s.counted t z g))
  let w := s.walk e
  obtain ⟨J,avoid⟩ := avoidRooms w (s.initial ++ l.flatMap s.incident)
  have clean (i) (hi : J ≤ i) := s.localRule e i
    (fun a => avoid i hi (List.mem_append_left _ a))
    (fun t a => avoid i hi (List.mem_append_right _ (by
      obtain ⟨z,q,r⟩ := List.mem_flatMap.mp a
      exact List.mem_flatMap.mpr ⟨z,h t z q,r⟩)))
  exact w.noClean J ⟨fun i hi => (clean i hi).1,
    fun i hi => (clean i hi).2.1,fun i hi => (clean i hi).2.2⟩

theorem planeTwelve (s : PlaneRun) : Unbounded s.twelfth :=
  liftTwelve s.frames (planeFive s)
end Twelve
#print axioms Twelve.planeTwelve
