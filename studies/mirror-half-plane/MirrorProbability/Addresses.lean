import MirrorProbability.Adaptive
import MirrorProbability.Diagonals
open MeasureTheory ProbabilityTheory Set Filter
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical
variable {v : Word} (V : Both v) (a : ℕ)

def upper (c : Cell) : Cell := if 0 ≤ c.2 then c else mirror c

theorem upper_ge (c : Cell) : 0 ≤ (upper c).2 := by
  unfold upper; split <;> simp_all [mirror]
  omega

theorem upper_mirror (c : Cell) : upper (mirror c) = upper c := by
  unfold upper
  rw [mirror_twice]
  split <;> split <;> simp_all [mirror] <;> omega

theorem upper_iff (c d : Cell) : upper c = upper d ↔ pairAt c d := by
  constructor
  · unfold upper
    split <;> split <;> intro e
    · exact .inl e.symm
    · exact .inr (by rw [e,mirror_twice])
    · exact .inr e.symm
    · exact .inl (by simpa only [mirror_twice] using congrArg mirror e.symm)
  · rintro (rfl|rfl)
    · rfl
    · exact (upper_mirror _).symm

def runAt (x : Tape) := walk (fun k => byTurn V (x k)) a
def frame (x : Tape) (t : ℕ) := (runAt V a x t).1
def count (x : Tape) (t : ℕ) := (runAt V a x t).2
def epoch (x : Tape) : ℕ → ℕ
  | 0 => 0
  | t+1 => if (frame V a x (t+1)).pos = home then t+1 else epoch x t

theorem ep_le (x : Tape) (t : ℕ) : epoch V a x t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [epoch]; split <;> omega

theorem ep_mono (x : Tape) : Monotone (epoch V a x) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := ep_le V a x i
  rw [epoch.eq_2]
  split <;> omega

theorem count_mono (x : Tape) : Monotone (count V a x) :=
  cnt_mono (fun k => byTurn V (x k)) a

theorem frame_step (x : Tape) (t : ℕ) :
    frame V a x (t+1) = tick (byTurn V (x (count V a x t))) (frame V a x t) := rfl

theorem count_step (x : Tape) (t : ℕ) :
    count V a x (t+1) = if fresh (frame V a x t) then count V a x t + 1 else count V a x t := rfl

theorem no_reset (x : Tape) (t : ℕ) (h : (frame V a x (t+1)).pos ≠ home) :
    frame V a x (t+1) = moved v (prepare (byTurn V (x (count V a x t))) (frame V a x t)) := by
  rw [frame_step,tick,finish] at *
  split <;> simp_all [beginLap]

theorem hit_step (x : Tape) (t : ℕ) (h : (frame V a x (t+1)).pos ≠ home) (c : Cell) :
    (frame V a x (t+1)).hits c = (frame V a x t).hits c +
    (if c = (frame V a x t).pos.1 then 1 else 0) := by
  rw [no_reset V a x t h]
  unfold prepare
  split <;> rfl

theorem stamped (x : Tape) (t u : ℕ) (lt : t < u)
    (e : epoch V a x t = epoch V a x u) :
    0 < (frame V a x u).hits (frame V a x t).pos.1 := by
  induction u with
  | zero => omega
  | succ u ih =>
    have b := ep_le V a x t
    rw [epoch.eq_2] at e
    split at e
    · omega
    · rename_i ne
      rw [hit_step V a x u ne]
      by_cases z : t = u
      · subst u; simp
      · have := ih (by omega) e; omega

def key (x : Tape) (t : ℕ) : Addr := (epoch V a x t, upper (frame V a x t).pos.1)

theorem earlier_key (x : Tape) (t u : ℕ) (lt : t < u) (f : fresh (frame V a x u)) :
    key V a x t ≠ key V a x u := by
  intro eq
  have ⟨e,d⟩ := Prod.mk.inj eq
  have z := stamped V a x t u lt e
  rcases (upper_iff _ _).mp d.symm with h|h
  · rw [h,f.1] at z; omega
  · rw [h,f.2] at z; omega

def ask (x : Tape) (k t : ℕ) : Prop := count V a x t = k ∧ fresh (frame V a x t)

theorem ask_lt (x : Tape) (k t u : ℕ) (at_t : ask V a x k t) (lt : t < u) :
    k < count V a x u := by
  have h := count_mono V a x (show t+1 ≤ u by omega)
  rw [count_step,ite_eq_left at_t.2,at_t.1] at h
  omega

theorem ask_unique (x : Tape) (k t u : ℕ) (h : ask V a x k t) (g : ask V a x k u) : t = u := by
  rcases lt_trichotomy t u with lt|eq|lt
  · exact False.elim ((ask_lt V a x k t u h lt).ne g.1.symm)
  · exact eq
  · exact False.elim ((ask_lt V a x k u t g lt).ne h.1.symm)

def query (x : Tape) (k : ℕ) : Addr :=
  if h : ∃ t, ask V a x k t then key V a x h.choose else (k,(0,-1))

theorem query_ask (x : Tape) (k t : ℕ) (h : ask V a x k t) :
    query V a x k = key V a x t := by
  rw [query, dite_eq_left (show ∃ t, ask V a x k t from ⟨_,h⟩)]
  exact congrArg _ (ask_unique V a x k _ _ (Exists.choose_spec _) h)

theorem query_inj (x : Tape) : Function.Injective (query V a x) := by
  intro i j e
  unfold query at e
  split at e <;> split at e
  · rename_i p q
    rcases lt_trichotomy p.choose q.choose with lt|eq|lt
    · exact False.elim (earlier_key V a x _ _ lt q.choose_spec.2 e)
    · exact p.choose_spec.1.symm.trans (by rw [eq];exact q.choose_spec.1)
    · exact False.elim (earlier_key V a x _ _ lt p.choose_spec.2 e.symm)
  · have z := congrArg (fun b : Addr => b.2.2) e
    simp only [key] at z
    have := upper_ge (frame V a x (Exists.choose (show ∃ t, ask V a x i t from by assumption))).pos.1
    omega
  · have z := congrArg (fun b : Addr => b.2.2) e
    simp only [key] at z
    have := upper_ge (frame V a x (Exists.choose (show ∃ t, ask V a x j t from by assumption))).pos.1
    omega
  · exact congrArg Prod.fst e

theorem same_before (x y : Tape) (k : ℕ) (past : ∀ j, j < k → x j = y j) (t : ℕ)
    (le : count V a x t ≤ k) : frame V a x t = frame V a y t ∧ count V a x t = count V a y t ∧
      epoch V a x t = epoch V a y t := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨state,num,ep⟩ := ih ((count_mono V a x (Nat.le_succ t)).trans le)
    have z : count V a x (t+1) = count V a y (t+1) := by
      rw [count_step,count_step,state,num]
    have w : frame V a x (t+1) = frame V a y (t+1) := by
      rw [frame_step,frame_step,← state,← num]
      by_cases f : fresh (frame V a x t)
      · rw [count_step,ite_eq_left f] at le
        rw [past _ le]
      · simp [tick,prepare,f]
    exact ⟨w,z,by rw [epoch.eq_2,epoch.eq_2,w,ep]⟩

theorem query_past (x y : Tape) (k : ℕ) (past : ∀ j, j < k → x j = y j) :
    query V a x k = query V a y k := by
  by_cases ex : ∃ t, ask V a x k t
  · obtain ⟨t,h⟩ := ex
    obtain ⟨w,z,e⟩ := same_before V a x y k past t h.1.le
    have g : ask V a y k t := ⟨z.symm.trans h.1, w ▸ h.2⟩
    rw [query_ask V a x k t h,query_ask V a y k t g,key,key,e,w]
  · have ey : ¬∃ t, ask V a y k t := by
      rintro ⟨t,h⟩
      have q := same_before V a y x k (fun j l => (past j l).symm) t h.1.le
      exact ex ⟨t,q.2.1.symm.trans h.1, q.1 ▸ h.2⟩
    simp [query,ex,ey]

def scan : Policy := ⟨query V a,query_past V a,query_inj V a⟩

theorem reveal (y : Fields) (t : ℕ) (h : fresh (frame V a ((scan V a).read y) t)) :
    (scan V a).read y (count V a ((scan V a).read y) t) = y (key V a ((scan V a).read y) t) := by
  exact ((scan V a).read_at y _).trans (congrArg y (query_ask V a _ _ t ⟨rfl,h⟩))
end
end TurmiteLean.Redraw.Probability
