import Redraw.Model

/-!
At every finite time there is a symmetric certified opening that explains
the entire current prefix. Only the pairs stamped so far need changing.
The witness and its finite contour may change with the prefix.
-/
namespace TurmiteLean.Redraw
open TurmiteLean.Highways TurmiteLean.EvenDilation
variable {v : Word} {s : Frame}

def Symm (g : Grid) := ∀ x, g (mirror x) = g x

structure Good (v : Word) (s : Frame) : Prop where
  ok : Admissible v s.opening
  sym : Symm s.opening
  trace : ∃ j, j < period (letters v s.opening) ∧
    s.pos = follow (letters v s.opening) home j ∧
    s.hits = visits (letters v s.opening) j

theorem begin_good {g : Grid} (a : Admissible v g) (h : Symm g) :
    Good v (beginLap g) :=
  ⟨a,h,0,a.closed.positive,rfl,funext fun x => (visits_zero _ x).symm⟩

theorem keep_certificate {g h : Grid} {l : Position → Nat} (K : IsCertificate v g l)
    (same : ∀ x, tag v (h x) = tag v (g x)) : IsCertificate v h l := by
  constructor
  · intro p hp
    have spec := tag_eq.mp (same p.1)
    by_cases e : letters v h p.1 = letters v g p.1
    · rw [show next (letters v h) p = next (letters v g) p by simp only [next,e]]
      exact K.along _ hp
    · rw [next_other_letter _ _ p e, K.along _ (proper_flip hp)]
      have hh : h p.1 % 2 = 0 := by
        apply Classical.byContradiction; intro hn
        exact e (spec.2 hn)
      have hc := K.cell _ hp
      omega
  · intro p hp
    exact (tag_eq.mp (same _)).1.trans (K.cell _ hp)

theorem patch_ok (G : Good v s) (d : Draw v) :
    Admissible v (patch s (d.pick (s.opening s.pos.1))).opening := by
  obtain ⟨S,a,H⟩ := G.ok.finite
  obtain ⟨l,K⟩ := G.ok.certified
  refine ⟨?_,⟨s.pos.1 :: mirror s.pos.1 :: S,a,?_⟩,l,keep_certificate K ?_⟩
  · intro y
    simp only [patch]
    split
    · exact d.valid _ (G.ok.valid _)
    · exact G.ok.valid _
  · intro y hy
    simp only [List.mem_cons, not_or] at hy
    simp [patch, pairAt, hy.1, hy.2.1, H y hy.2.2]
  · intro y
    simp only [patch]
    split
    · rename_i h
      rw [d.keep _ (G.ok.valid _)]
      rcases h with h|h <;> rw [h]
      rw [G.sym]
    · rfl

/-- The new frozen field agrees wherever the old prefix has gone.
Induction proves that no shorter closing time was introduced. -/
theorem extend_trace {r u : Cell → Rotor} {L M : Nat} (C : Closed r L) (D : Closed u M)
    {j : Nat} (hj : j < L) (same : ∀ y, visits r j y ≠ 0 → u y = r y) :
    j < M ∧ follow u home j = follow r home j ∧ visits u j = visits r j := by
  induction j with
  | zero => exact ⟨D.positive,rfl,funext fun x => (visits_zero u x).trans (visits_zero r x).symm⟩
  | succ j ih =>
    have lt : j < L := by omega
    obtain ⟨sm,eq,vs⟩ := ih lt (by
      intro y hy
      apply same
      have := visits_mono r (show j ≤ j+1 by omega) y
      omega)
    have turn := same (follow r home j).1 (by rw [C.visits_succ lt,ite_eq_left rfl]; omega)
    have ep : follow u home (j+1) = follow r home (j+1) := by
      simp only [follow,eq,next,turn]
    refine ⟨?_,ep,?_⟩
    · apply Classical.byContradiction; intro h
      have fin : j+1 = M := by omega
      exact C.least (j+1) (by omega) hj (ep.symm.trans (fin.symm ▸ D.back : follow u home (j+1) = home))
    · funext x
      rw [D.visits_succ sm,C.visits_succ lt,eq,vs]

theorem prepare_good (G : Good v s) (d : Draw v) : Good v (prepare d s) := by
  unfold prepare
  split
  · rename_i hf
    obtain ⟨j,hj,hp,hv⟩ := G.trace
    have ok := patch_ok G d
    refine ⟨ok,?_,j,?_⟩
    · intro y
      simp only [patch,pair_mirror,G.sym y]
    · have t := extend_trace G.ok.closed ok.closed hj (by
        intro y hy
        have no : ¬ pairAt s.pos.1 y := by
          rw [← hv] at hy
          rintro (h|h)
          · exact hy (h.symm ▸ hf.1)
          · exact hy (h.symm ▸ hf.2)
        simp only [letters,patch,ite_eq_right no])
      exact ⟨t.1,hp.trans t.2.1.symm,hv.trans t.2.2.symm⟩
  · exact G

theorem at_head (G : Good v s) :
    s.hits s.pos.1 ≤ 1 ∧ (s.hits s.pos.1 = 1 → s.opening s.pos.1 % 2 = 0) := by
  obtain ⟨j,hj,hp,hv⟩ := G.trace
  have c := G.ok.closed
  have b := visits_mono (letters v s.opening) (Nat.succ_le_of_lt hj) s.pos.1
  rw [c.visits_full, c.visits_succ hj, ← hp, ite_eq_left rfl, ← hv] at b
  have bound := passes_le_two (letters v s.opening) s.pos.1
  obtain ⟨_,K⟩ := G.ok.certified
  exact ⟨by omega,fun _ => even_of_two_passes K _ (by omega)⟩

theorem moved_pos (G : Good v s) :
    (moved v s).pos = next (letters v s.opening) s.pos := by
  have hv := G.ok.valid s.pos.1
  obtain ⟨h1,h2⟩ := at_head G
  have small : s.opening s.pos.1 + s.hits s.pos.1 < size v := by unfold size; omega
  have q : (s.opening s.pos.1 + s.hits s.pos.1) / 2 = s.opening s.pos.1 / 2 := by omega
  have h : letter (dilate v 2 (by decide)) (visible v s s.pos.1) = letters v s.opening s.pos.1 := by
    rw [letter_dilate, visible, Nat.mod_eq_of_lt small, q]
    rfl
  unfold letter at h
  simp only [moved, physical, pose, step, State.read, h, next]

theorem finish_good (G : Good v s) : Good v (finish v (moved v s)) := by
  obtain ⟨j,hj,hp,hv⟩ := G.trace
  have c := G.ok.closed
  have head : (moved v s).pos = follow (letters v s.opening) home (j+1) := by
    rw [moved_pos G,hp]; rfl
  have counts : (moved v s).hits = visits (letters v s.opening) (j+1) := by
    funext x
    rw [c.visits_succ hj, ← hp, ← hv]
    rfl
  unfold finish
  split
  · rename_i h
    have eq : j+1 = period (letters v s.opening) := by
      apply Classical.byContradiction; intro hne
      exact c.least (j+1) (by omega) (by omega) (head.symm.trans h)
    have ends : visible v (moved v s) = after v s.opening := by
      funext x
      unfold visible
      rw [counts, eq, c.visits_full]
      rfl
    rw [ends]
    apply begin_good G.ok.after
    have sym : ∀ x, letters v s.opening (mirror x) = letters v s.opening x :=
      fun x => by simp only [letters, G.sym x]
    intro x
    simp only [after, G.sym x, passes_mirror c sym]
  · rename_i h
    have ne : j+1 ≠ period (letters v s.opening) := by
      intro e
      apply h
      rw [head,e,c.back]
    exact ⟨G.ok,G.sym,j+1,by change j+1 < period (letters v s.opening); omega,head,counts⟩

theorem walk_good (tape : Nat → Draw v) {a : Nat} (ha : a < size v) (t : Nat) :
    Good v (walk tape a t).1 := by
  induction t with
  | zero => exact begin_good (uniform_start v a ha) (fun _ => rfl)
  | succ t ih => exact finish_good (prepare_good ih (tape (walk tape a t).2))

/-- At a fresh pair the old visible symbol is the opening symbol. -/
theorem fresh_read (G : Good v s) (f : fresh s) :
    visible v s s.pos.1 = s.opening s.pos.1 := by
  rw [visible,f.1,Nat.add_zero,size,Nat.mod_eq_of_lt (G.ok.valid _)]

/-- The lazy operation agrees pointwise with overwriting the two visible
colours, stamping by visit count, then taking the physical step. -/
theorem prepare_visible (G : Good v s) (d : Draw v) (x : Cell) :
    visible v (prepare d s) x =
    if fresh s ∧ pairAt s.pos.1 x then d.pick (visible v s s.pos.1)
    else visible v s x := by
  by_cases f : fresh s
  · rw [prepare,ite_eq_left f,fresh_read G f]
    by_cases p : pairAt s.pos.1 x
    · have z : s.hits x = 0 := by
        rcases p with h|h
        · rw [h]; exact f.1
        · rw [h]; exact f.2
      simp only [visible,patch,ite_eq_left p,z,Nat.add_zero,
        Nat.mod_eq_of_lt (d.valid _ (G.ok.valid _)),ite_eq_left (And.intro f p)]
    · simp [visible,patch,p]
  · simp [prepare,f]

/-- A locked opening can never be read for a second time. -/
theorem no_locked_repeat (G : Good v s)
    (h : tag v (s.opening s.pos.1) ≠ none) : s.hits s.pos.1 = 0 := by
  have ne : s.opening s.pos.1 % 2 ≠ 0 := by
    intro e
    exact h (by simp [tag,e])
  have := at_head G
  omega

/-- A home pose resets the counter, including at the initial instant. -/
theorem home_reset (G : Good v s) (r : s.pos = home) : s.hits = fun _ => 0 := by
  obtain ⟨j,hj,hp,hv⟩ := G.trace
  have z : j = 0 := by
    apply Classical.byContradiction; intro hz
    exact G.ok.closed.least j (by omega) hj (hp.symm.trans r)
  funext x
  rw [hv,z,visits_zero]

/-- Every return has a symmetric physical board carrying a certificate. -/
theorem at_return (G : Good v s) (r : s.pos = home) :
    Symm (visible v s) ∧ Admissible v (visible v s) := by
  obtain ⟨j,hj,hp,hv⟩ := G.trace
  have z : j = 0 := by
    apply Classical.byContradiction; intro hz
    exact G.ok.closed.least j (by omega) hj (hp.symm.trans r)
  have e : visible v s = s.opening := by
    funext x
    rw [visible, hv, z, visits_zero, Nat.add_zero, size, Nat.mod_eq_of_lt (G.ok.valid x)]
  rw [e]
  exact ⟨G.sym,G.ok⟩

end TurmiteLean.Redraw
