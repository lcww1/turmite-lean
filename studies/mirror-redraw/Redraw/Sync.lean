import Redraw.Prefix

/-!
The choices are deterministic parameters. Only equality of turns drawn
on free sites is required, not equality of indices, lengths or words.
-/
namespace TurmiteLean.Redraw
open TurmiteLean.Highways TurmiteLean.EvenDilation
variable {v w : Word} {s t : Frame}

structure Sync (v w : Word) (s t : Frame) : Prop where
  pos : s.pos = t.pos
  hits : s.hits = t.hits
  tags : ∀ x, tag v (s.opening x) = tag w (t.opening x)
  chosen : ∀ x, ¬ (s.hits x = 0 ∧ s.hits (mirror x) = 0) →
    letters v s.opening x = letters w t.opening x

theorem Sync.fresh_iff (H : Sync v w s t) : fresh s ↔ fresh t := by
  simp only [fresh,H.pos,H.hits]

theorem good_hits (G : Good v s) (x : Cell) :
    s.hits x ≤ 2 ∧ (s.hits x = 2 → s.opening x % 2 = 0) := by
  obtain ⟨j,hj,_,hv⟩ := G.trace
  have e := visits_mono (letters v s.opening) (Nat.le_of_lt hj) x
  rw [G.ok.closed.visits_full,← hv] at e
  have := passes_le_two (letters v s.opening) x
  obtain ⟨_,K⟩ := G.ok.certified
  exact ⟨by omega,fun _ => even_of_two_passes K _ (by omega)⟩

/-- A positive count can produce a locked index only from one read at a
free site. Its new locked turn is the turn chosen at first read. -/
theorem tag_after {a h : Nat} (valid : a < size v)
    (b : h ≤ 2) (e : h = 2 → a%2 = 0) :
    tag v ((a+h) % size v) =
      if h = 0 then tag v a else
      if h = 1 ∧ a%2 = 0 then some (letter v (a/2)) else none := by
  by_cases h0 : h = 0
  · rw [h0,Nat.add_zero,Nat.mod_eq_of_lt valid,ite_eq_left rfl]
  rw [ite_eq_right h0]
  unfold tag size
  unfold size at valid
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 _)]
  split
  · split
    · omega
    · rfl
  · have small : a+h < 2 * v.turns.length := by omega
    rw [Nat.mod_eq_of_lt small,show (a+h)/2 = a/2 by omega]
    exact (ite_eq_left (by omega : h = 1 ∧ a%2 = 0)).symm

def Bounded (s : Frame) := ∀ x, s.hits x ≤ 2 ∧ (s.hits x = 2 → s.opening x % 2 = 0)

theorem project (vs : ∀ x, s.opening x < size v) (vt : ∀ x, t.opening x < size w)
    (G : Bounded s) (J : Bounded t) (H : Sync v w s t) (x : Cell) :
    tag v (visible v s x) = tag w (visible w t x) := by
  have a := G x
  have b := J x
  unfold visible
  rw [tag_after (vs _) a.1 a.2,tag_after (vt _) b.1 b.2,← H.hits,
      (tag_eq.mp (H.tags x)).1,H.tags x]
  by_cases h : s.hits x = 0
  · simp [h]
  · have L := H.chosen x (fun e => h e.1)
    unfold letters at L
    rw [L]

theorem prepared_sync (G : Good v s) (J : Good w t) (H : Sync v w s t)
    {d : Draw v} {e : Draw w} (M : Matched d e) :
    Sync v w (prepare d s) (prepare e t) ∧
    letters v (prepare d s).opening (prepare d s).pos.1 =
      letters w (prepare e t).opening (prepare e t).pos.1 := by
  by_cases f : fresh s
  · rw [prepare,prepare,ite_eq_left f,ite_eq_left (H.fresh_iff.mp f)]
    have vs : s.opening s.pos.1 < size v := G.ok.valid _
    have vt : t.opening t.pos.1 < size w := J.ok.valid _
    have eq := H.tags s.pos.1
    have eq' : tag v (s.opening s.pos.1) = tag w (t.opening t.pos.1) := by
      exact eq.trans (by rw [H.pos])
    have rd := d.keep _ vs
    have re := e.keep _ vt
    have picked := rd.trans (eq'.trans re.symm)
    have same : letter v (d.pick (s.opening s.pos.1) / 2) =
        letter w (e.pick (t.opening t.pos.1) / 2) := by
      by_cases z : s.opening s.pos.1 % 2 = 0
      · exact M _ _ vs vt z ((tag_eq.mp eq').1.symm.trans z)
      · exact (tag_eq.mp picked).2 (by rw [(tag_eq.mp rd).1]; exact z)
    refine ⟨⟨H.pos,H.hits,?_,?_⟩,?_⟩
    · intro x
      simp only [patch,← H.pos] at picked ⊢
      split
      · exact picked
      · exact H.tags x
    · intro x hx
      simp only [letters,patch,← H.pos] at same ⊢
      split
      · exact same
      · exact H.chosen _ hx
    · simpa only [letters,patch,ite_eq_left (show pairAt s.pos.1 s.pos.1 from Or.inl rfl),
        ite_eq_left (show pairAt t.pos.1 t.pos.1 from Or.inl rfl)] using same
  · rw [prepare,prepare,ite_eq_right f,ite_eq_right (mt H.fresh_iff.mpr f)]
    exact ⟨H,(H.chosen s.pos.1 f).trans (by rw [H.pos])⟩

theorem moved_bound (G : Good v s) : Bounded (moved v s) := by
  intro x
  by_cases hx : x = s.pos.1
  · subst x
    have := at_head G
    simp only [moved,ite_true]
    omega
  · simpa only [moved,ite_eq_right hx,Nat.add_zero] using good_hits G x

theorem move_sync (G : Good v s) (J : Good w t) (H : Sync v w s t)
    (same : letters v s.opening s.pos.1 = letters w t.opening t.pos.1) :
    Sync v w (moved v s) (moved w t) := by
  refine ⟨?_,?_,H.tags,?_⟩
  · rw [moved_pos G, moved_pos J]
    unfold next
    rw [same,H.pos]
  · simp only [moved,H.hits,H.pos]
  · intro x hx
    by_cases was : s.hits x = 0 ∧ s.hits (mirror x) = 0
    · by_cases eq : x = s.pos.1
      · exact (congrArg (letters v s.opening) eq).trans
          (same.trans (congrArg (letters w t.opening) (eq.trans (congrArg Prod.fst H.pos)).symm))
      · have m : mirror x = s.pos.1 := by
          apply Classical.byContradiction; intro hn
          exact hx (by simp [moved,was.1,was.2,eq,hn])
        change letters v s.opening x = letters w t.opening x
        unfold letters at same ⊢
        rw [← G.sym x, ← J.sym x, m]
        exact same.trans (by rw [H.pos])
    · exact H.chosen _ was

theorem tick_sync (G : Good v s) (J : Good w t) (H : Sync v w s t)
    {d : Draw v} {e : Draw w} (M : Matched d e) :
    Sync v w (tick d s) (tick e t) := by
  obtain ⟨P,L⟩ := prepared_sync G J H M
  have g := prepare_good G d
  have j := prepare_good J e
  have R := move_sync g j P L
  simp only [tick,finish, R.pos]
  split
  · refine ⟨rfl,rfl,?_,fun x hx => False.elim (hx ⟨rfl,rfl⟩)⟩
    exact project g.ok.valid j.ok.valid (moved_bound g) (moved_bound j) R
  · exact R

/-- Coupling for every physical time. No assumption that any lap closes. -/
theorem coupled {a b : Nat} (ha : a < size v) (hb : b < size w)
    (init : tag v a = tag w b)
    {D : Nat → Draw v} {E : Nat → Draw w} (M : ∀ k, Matched (D k) (E k)) (n : Nat) :
    Sync v w (walk D a n).1 (walk E b n).1 ∧ (walk D a n).2 = (walk E b n).2 := by
  induction n with
  | zero => exact ⟨⟨rfl,rfl,fun _ => init,fun _ h => False.elim (h ⟨rfl,rfl⟩)⟩,rfl⟩
  | succ n ih =>
    simp only [walk]
    rw [ih.2]
    refine ⟨tick_sync (walk_good D ha n) (walk_good E hb n) ih.1 (M _),?_⟩
    simp only [ih.1.fresh_iff]

theorem pose_and_classes {a b : Nat} (ha : a < size v) (hb : b < size w)
    (init : tag v a = tag w b)
    {D : Nat → Draw v} {E : Nat → Draw w} (M : ∀ k, Matched (D k) (E k)) (n : Nat) :
    (walk D a n).1.pos = (walk E b n).1.pos ∧
    ∀ x, tag v (visible v (walk D a n).1 x) = tag w (visible w (walk E b n).1 x) := by
  have g := walk_good D ha n
  have j := walk_good E hb n
  have h := (coupled ha hb init M n).1
  exact ⟨h.pos,project g.ok.valid j.ok.valid (good_hits g) (good_hits j) h⟩

end TurmiteLean.Redraw
