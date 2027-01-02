import Balance
import PairTrack
open Finset AtlasBridge.Boundary
namespace WordAnt.Paired
open Interior (FullWall fitsFull completeWall)
open Discount
open Sharp (slot)
open Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Edge (f : Site → ℤ) (pos : Bool) (h z : Site) : Prop :=
  f z = if pos then f h + 205 else f h - 204

theorem acrossEdge {f : Site → ℤ} (axis : f = Prod.fst ∨ f = Prod.snd)
    {pos : Bool} {h z r : Site} (e : Edge f pos h z) (c : Corner z r)
    (b : height f pos h r < 205) :
    height f pos h r = 204 ∧ height f pos h (opp z r) = 205 := by
  rcases axis with rfl|rfl <;> cases pos <;>
    simp only [height,Edge,Corner,opp,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem edgeR {f : Site → ℤ} (axis : f = Prod.fst ∨ f = Prod.snd) {pos : Bool}
    {s : State 5} {t : ℕ}
    (before : ∀ u < t+1, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < 205)
    {u : ℕ} (hu : u < t) (e : Edge f pos (roomAt RRRLL s 0) (run RRRLL s u).site) :
    letterAt RRRLL s u = .R := by
  apply not_L.mp
  intro a
  have b := before (u+1) (by omega)
  rw [roomAt_succ,ite_eq_left a] at b
  have g := (acrossEdge axis e (corner_room _ _) (before u (by omega))).2
  exact (not_lt.mpr (le_of_eq g.symm)) b

theorem edgeLimit {f : Site → ℤ} (axis : f = Prod.fst ∨ f = Prod.snd) {pos : Bool}
    {s : State 5} (zero : ∀ z, s.phase z = 0) {t : ℕ}
    (before : ∀ u < t+1, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < 205)
    {z : Site} (e : Edge f pos (roomAt RRRLL s 0) z) :
    visits RRRLL s t z ≤ 3 := by
  suffices ∀ u ≤ t, visits RRRLL s u z ≤ 3 from this t le_rfl
  intro u
  induction u with
  | zero => simp [visits]
  | succ u ih =>
    intro hu
    have k := ih (by omega)
    rw [visits_succ]
    split
    next eq =>
      have a := edgeR axis before (u := u) (by omega) (eq ▸ e)
      unfold letterAt at a
      rw [eq,phase_run,zero,zero_add] at a
      by_cases p : visits RRRLL s u z = 3
      · rw [p] at a
        contradiction
      · omega
    next => omega

def back (z : Site) (d : Dir) := ahead z (turn .L (turn .L d))

theorem another (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (z : Site) (d : Dir) :
    ∃ y, y ≠ z ∧ f y = f z ∧ (y = ahead z (turn .R d) ∨ y = back z d) := by
  rcases axis with rfl|rfl <;> cases d <;>
    first | (refine ⟨_,?_,?_,Or.inl rfl⟩ <;> simp [ahead,turn,Prod.ext_iff]; done)
          | (refine ⟨_,?_,?_,Or.inr rfl⟩ <;> simp [back,ahead,turn,Prod.ext_iff])

theorem sameDir (z : Site) (d g : Dir) (eq : rightRoom z d = rightRoom z g) : d = g := by
  cases d <;> cases g <;> simp [rightRoom,Prod.ext_iff] at * <;> omega

def Twin (f : Site → ℤ) (pos : Bool) (s : State 5) (T : ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ f u = f v ∧
    f u = (if pos then f (roomAt RRRLL s 0) + 204 else f (roomAt RRRLL s 0) - 203) ∧
    ajar RRRLL (run RRRLL s T) u = true ∧ ajar RRRLL (run RRRLL s T) v = true

open Frontier (Clear)
theorem mate {f : Site → ℤ} (axis : f = Prod.fst ∨ f = Prod.snd) {pos : Bool}
    {s : State 5} (zero : ∀ z, s.phase z = 0) {t : ℕ}
    (before : ∀ u < t+1, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < 205)
    (hd : 205 ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s (t+1)))
    (a : letterAt RRRLL s t = .L) :
    (∃ y, Edge f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s (t+1) y = 3) ∧
      (Pair RRRLL (run RRRLL s (t+1)) → Twin f pos s (t+1)) ∧
    (∀ j : ℕ, j+2 < 205 → Detail RRRLL (run RRRLL s (t+1)) (beyond f pos (roomAt RRRLL s 0) j)) ∧
    Clear RRRLL (run RRRLL s (t+1)) ∧
      ∀ j : ℕ, j < 205 →
        slot (run RRRLL s (t+1)).site (run RRRLL s (t+1)).dir 4 4 ∈
          beyond f pos (roomAt RRRLL s 0) j := by
  let z := (run RRRLL s t).site
  let d := (run RRRLL s t).dir
  have e : Edge f pos (roomAt RRRLL s 0) z := by
    rw [roomAt_succ,ite_eq_left a] at hd
    have b := before t (by omega)
    have c : Corner z (roomAt RRRLL s t) := corner_room _ _
    change 205 ≤ height f pos (roomAt RRRLL s 0) (opp z (roomAt RRRLL s t)) at hd
    rcases axis with rfl|rfl <;> cases pos <;>
      simp only [Edge,Corner,height,opp,ite_true,Bool.false_eq_true,ite_false] at b hd c ⊢ <;> omega
  have reads : visits RRRLL s t z = 3 := by
    have h := edgeLimit axis zero before e
    change RRRLL ((run RRRLL s t).phase z) = .L at a
    rw [phase_run,zero,zero_add] at a
    interval_cases k : visits RRRLL s t z <;> first | rfl | contradiction
  obtain ⟨y,ne,fy,hy⟩ := another f axis z d
  have ey : Edge f pos (roomAt RRRLL s 0) y := fy.trans e
  have prior (u : ℕ) (hu : u < t+1) (eq : (run RRRLL s u).site = z) :
      0 < u ∧ (run RRRLL s u).dir = d := by
    have cu : Corner z (roomAt RRRLL s u) := eq ▸ corner_room _ _
    have ct : Corner z (roomAt RRRLL s t) := corner_room _ _
    have b := (acrossEdge axis e cu (before u (by omega))).1
    have same : roomAt RRRLL s u = roomAt RRRLL s t := by
      rcases corner_same ct cu ((col_roomAt RRRLL s t).trans (col_roomAt RRRLL s u).symm) with h|h
      · exact h
      · have := (acrossEdge axis e ct (before t (by omega))).2
        rw [h] at b
        omega
    constructor
    · by_contra! h
      rw [show u = 0 by omega] at b
      simp [height] at b
    · apply sameDir z
      unfold roomAt at same
      rw [eq] at same
      exact same
  have up := edgeLimit axis zero before ey
  have forward : y = ahead z (turn .R d) := by
    rcases hy with hy|hy
    · exact hy
    exfalso
    have high : visits RRRLL s (t+1) z ≤ visits RRRLL s t y := by
      unfold visits
      apply card_le_card_of_injOn (fun u => u-1)
      · intro u hu
        obtain ⟨lt,eq⟩ := mem_filter.mp hu
        have lt := mem_range.mp lt
        obtain ⟨p,dr⟩ := prior u lt eq
        refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
        dsimp only
        rw [hy,← eq,← dr]
        cases u with
        | zero => omega
        | succ v =>
          rw [Nat.succ_sub_one,run,step_site,step_dir]
          generalize turn _ _ = g
          cases g <;> simp [back,ahead,turn]
      · intro u hu v hv eq
        have m (u : ℕ) (h : u ∈ (range (t+1)).filter fun i => (run RRRLL s i).site = z) : 0 < u :=
          (prior u (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2).1
        have := m u hu
        have := m v hv
        change u-1 = v-1 at eq
        omega
    rw [visits_succ,ite_eq_left (show (run RRRLL s t).site = z from rfl)] at high
    omega
  have many : visits RRRLL s t z ≤ visits RRRLL s (t+1) y := by
    unfold visits
    clear hy
    have hy := forward
    · apply card_le_card_of_injOn (fun u => u+1)
      · intro u hu
        obtain ⟨lt,eq⟩ := mem_filter.mp hu
        have lt := mem_range.mp lt
        have dr := (prior u (by omega) eq).2
        have r := edgeR axis before lt (show Edge f pos (roomAt RRRLL s 0) (run RRRLL s u).site by rwa [eq])
        unfold letterAt at r
        refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
        dsimp only
        rw [run,step_site,r,eq,dr,hy]
      · intro u _ v _ h
        exact Nat.succ.inj h
  have mateReads : visits RRRLL s (t+1) y = 3 := by
    refine le_antisymm ?_ (reads ▸ many)
    rw [visits_succ,ite_eq_right (show (run RRRLL s t).site ≠ y from Ne.symm ne)]
    omega
  constructor
  · refine ⟨y,ey,le_antisymm ?_ (reads ▸ many)⟩
    rw [visits_succ,ite_eq_right (show (run RRRLL s t).site ≠ y from Ne.symm ne)]
    omega
  have edgeClear (w : Site) (ew : Edge f pos (roomAt RRRLL s 0) w) (nw : w ≠ z) :
      ajar RRRLL (run RRRLL s (t+1)) w = false := by
    suffices ∀ v ≤ t+1, ajar RRRLL (run RRRLL s v) w = false from this _ le_rfl
    intro v
    induction v with
    | zero => intro; exact ajar_zero (zero _)
    | succ v ih =>
      intro hv
      rw [run,ajar_step RRRLL RRRLL_rule.2.1,ih (by omega)]
      by_cases eq : w = (run RRRLL s v).site
      · have lt : v < t := by
          have ne : v ≠ t := by rintro rfl; exact nw eq
          omega
        have q := edgeR axis before lt (eq ▸ ew)
        unfold letterAt at q
        simp [eq,q]
      · simp [eq]
  have fe : f (ahead z (turn .R d)) = f z := forward ▸ fy
  unfold letterAt at a
  have orient : height f pos (roomAt RRRLL s 0) (rightRoom z d) = 204 :=
    (acrossEdge axis e (corner_room _ _) (before t (by omega))).1
  let here (i j : ℤ) := loc (run RRRLL s (t+1)).site (run RRRLL s (t+1)).dir i j
  have H (i j : ℤ) : here i j = loc (ahead z (turn .L d)) (turn .L d) i j := by
    unfold here z d
    rw [run,step_site,step_dir,a]
  constructor
  · intro pair
    have twin (n : ℤ) (k : n = 3 ∨ n = 5)
        (m : ajar RRRLL (run RRRLL s (t+1)) (here (-1) n) = true) : Twin f pos s (t+1) := by
      refine ⟨here (-1) 2,here (-1) n,?_,?_,?_,pair.1,m⟩ <;>
        rw [H] <;> try rw [H]
      all_goals
        rcases axis with rfl|rfl <;> revert orient fe <;> cases d <;> cases pos <;> intro orient fe <;>
          simp [Edge,height,rightRoom,turn,ahead,loc,along,Prod.ext_iff] at orient e fe ⊢ <;> omega
    exact pair.2.elim (twin 3 (Or.inl rfl)) (twin 5 (Or.inr rfl))
  constructor
  · intro j hj
    refine ⟨?_,?_,?_,?_⟩
    · have yEq : here 0 2 = y := by
        rw [H,forward]
        cases d <;> simp [loc,turn,ahead,along] <;> omega
      change RRRLL ((run RRRLL s (t+1)).phase (here 0 2)) = .L
      rw [yEq,phase_run,zero,zero_add,mateReads]
      rfl
    · have none : visits RRRLL s (t+1) (here 2 3) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,eq⟩ := mem_filter.mp hv
        have b := before v (mem_range.mp hv)
        have c : Corner (here 2 3) (roomAt RRRLL s v) := eq ▸ corner_room _ _
        rw [H] at c
        rcases axis with rfl|rfl <;> revert c orient fe <;> cases d <;> cases pos <;> intro c orient fe <;>
          simp [Corner,Edge,height,rightRoom,turn,ahead,loc,along] at orient b c e fe <;> omega
      apply ajar_zero
      change (run RRRLL s (t+1)).phase (here 2 3) = 0
      rw [phase_run,zero,zero_add,none]
      rfl
    · have colT := col_roomAt RRRLL s (t+1)
      have pre := before t (by omega)
      unfold roomAt at hd colT pre ⊢
      rw [show run RRRLL s (t+1) = step RRRLL (run RRRLL s t) from rfl, step_site, step_dir, a] at hd colT ⊢
      unfold d z at fe
      generalize (run RRRLL s t).site = x at hd colT pre fe ⊢
      generalize (run RRRLL s t).dir = g at hd colT pre fe ⊢
      change f (ahead x (turn .R g)) = f x at fe
      constructor
      · rcases axis with rfl|rfl <;> cases g <;> cases pos <;>
          simp [slot,loc,along,turn,ahead,rightRoom,height] at hd pre fe ⊢ <;> omega
      · cases g <;> simp [slot,loc,along,turn,ahead,rightRoom,col] at colT ⊢ <;> omega
    · change ajar RRRLL (run RRRLL s (t+1)) (here 0 5) = false
      rw [H]
      apply edgeClear <;>
        rcases axis with rfl|rfl <;> revert fe <;> cases d <;> intro fe <;>
        simp [Edge,turn,ahead,loc,along,Prod.ext_iff] at e fe ⊢ <;> omega
  refine ⟨?_, ?_⟩
  swap
  · intro j hj
    have colT := col_roomAt RRRLL s (t+1)
    have pre := before t (by omega)
    unfold roomAt at hd colT pre ⊢
    rw [show run RRRLL s (t+1) = step RRRLL (run RRRLL s t) from rfl, step_site, step_dir, a] at hd colT ⊢
    unfold d z at fe
    generalize (run RRRLL s t).site = x at hd colT pre fe ⊢
    generalize (run RRRLL s t).dir = g at hd colT pre fe ⊢
    change f (ahead x (turn .R g)) = f x at fe
    constructor
    · rcases axis with rfl|rfl <;> cases g <;> cases pos <;>
        simp [slot,loc,along,turn,ahead,rightRoom,height] at hd pre fe ⊢ <;> omega
    · cases g <;> simp [slot,loc,along,turn,ahead,rightRoom,col] at colT ⊢ <;> omega
  unfold Clear
  rw [run,step_site,step_dir,a]
  change ajar RRRLL (run RRRLL s (t+1)) (loc (ahead z (turn .L d)) (turn .L d) 0 2) = false ∧
    ajar RRRLL (run RRRLL s (t+1)) (loc (ahead z (turn .L d)) (turn .L d) 0 3) = false ∧
    ajar RRRLL (run RRRLL s (t+1)) (loc (ahead z (turn .L d)) (turn .L d) 0 4) = false
  refine ⟨?_,?_,?_⟩ <;> apply edgeClear <;>
    rcases axis with rfl|rfl <;> revert fe <;> cases d <;> intro fe <;>
    simp [Edge,turn,ahead,loc,along,Prod.ext_iff] at e fe ⊢ <;> omega
end WordAnt.Paired
