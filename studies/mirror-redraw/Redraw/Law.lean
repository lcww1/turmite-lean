import Redraw.Flags

/-!
Count finite pose histories by finite lists, with multiplicity. No probability
library or limit is needed. A common denominator expands each turn-ticket in
one wheel by the length of the other wheel.
-/
namespace TurmiteLean.Redraw
open TurmiteLean.Highways TurmiteLean.EvenDilation

def Both (v : Word) := ∀ r : Rotor, ∃ i : Fin v.turns.length, letter v i.val = r

def EqualBias (v w : Word) : Prop :=
  w.turns.length * v.turns.count Rotor.right =
  v.turns.length * w.turns.count Rotor.right

def wheel (v w : Word) : List Rotor :=
  v.turns.flatMap (List.replicate w.turns.length)

theorem count_all (l : List Rotor) :
    l.count Rotor.left + l.count Rotor.right = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega

theorem count_wheel (l : List Rotor) (n : Nat) (r : Rotor) :
    (l.flatMap (List.replicate n)).count r = n * l.count r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.count_append,List.count_replicate,ih,List.count_cons]
    by_cases eq : a = r
    · simp [eq,Nat.mul_add,Nat.add_comm]
    · simp [eq]

theorem wheel_perm {v w : Word} (bias : EqualBias v w) : (wheel v w).Perm (wheel w v) := by
  apply List.perm_iff_count.mpr
  intro r
  unfold wheel
  rw [count_wheel,count_wheel]
  cases r with
  | right => exact bias
  | left =>
    have a := congrArg (w.turns.length * ·) (count_all v.turns)
    have b := congrArg (v.turns.length * ·) (count_all w.turns)
    rw [Nat.mul_add] at a b
    rw [Nat.mul_comm v.turns.length w.turns.length] at b
    unfold EqualBias at bias
    omega

/-- Each ticket represents one equally weighted pair slot, with repetitions. -/
def streams (l : List Rotor) : Nat → List (List Rotor)
  | 0 => [[]]
  | n+1 => l.flatMap fun r => (streams l n).map (List.cons r)

theorem streams_perm {l m : List Rotor} (e : l.Perm m) (n : Nat) :
    (streams l n).Perm (streams m n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [streams,streams]
    apply List.Perm.trans (e.flatMap_right (fun r => (streams l n).map (List.cons r)))
    suffices aux : ∀ z : List Rotor,
        (z.flatMap fun r => (streams l n).map (List.cons r)).Perm
        (z.flatMap fun r => (streams m n).map (List.cons r)) from aux m
    intro z
    induction z with
    | nil => exact List.Perm.refl _
    | cons a z hz => exact (ih.map (List.cons a)).append hz

theorem stream_length {l p : List Rotor} {n : Nat} (h : p ∈ streams l n) : p.length = n := by
  induction n generalizing p with
  | zero => simp [streams] at h; simp [h]
  | succ n ih =>
    rw [streams] at h
    obtain ⟨_,_,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h'
    simp [ih hu]

theorem used_le {v : Word} (D : Nat → Draw v) (a n : Nat) :
    (walk D a n).2 ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [walk]; split <;> omega

noncomputable def byTurn {v : Word} (V : Both v) (r : Rotor) : Draw v :=
  slot v (V r).choose

theorem byTurn_match {v w : Word} (V : Both v) (W : Both w) (r : Rotor) :
    Matched (byTurn V r) (byTurn W r) :=
  slot_match ((V r).choose_spec.trans (W r).choose_spec.symm)

/-- The fallback is unreachable up to n steps for a length-n tape. -/
noncomputable def tape {v : Word} (V : Both v) (p : List Rotor) (k : Nat) : Draw v :=
  byTurn V (p[k]?.getD .left)

noncomputable def history {v : Word} (V : Both v) (a n : Nat) (p : List Rotor) :
    List Position :=
  (List.range (n+1)).map fun i => (walk (tape V p) a i).1.pos

noncomputable def ensemble {v : Word} (V : Both v) (w : Word) (a n : Nat) :
    List (List Position) :=
  (streams (wheel v w) n).map (history V a n)

/-- Equality with multiplicity of entire finite pose histories after
clearing the common denominator. -/
theorem same_histories {v w : Word} (V : Both v) (W : Both w) (bias : EqualBias v w)
    {a b : Nat} (ha : a < size v) (hb : b < size w)
    (init : tag v a = tag w b) (n : Nat) :
    (ensemble V w a n).Perm (ensemble W v b n) := by
  have h : history V a n = history W b n := by
    funext p
    apply List.map_congr_left
    intro i _
    exact (coupled ha hb init (D := tape V p) (E := tape W p)
      (fun k => byTurn_match V W (p[k]?.getD .left)) i).1.pos
  unfold ensemble
  rw [h]
  exact (streams_perm (wheel_perm bias) n).map _

/-- Length-n streams include every independent choice of pair slots,
with repetitions. -/
theorem streams_count (l : List Rotor) (n : Nat) :
    (streams l n).length = l.length ^ n := by
  induction n with
  | zero => simp [streams]
  | succ n ih =>
    simp only [streams,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,ih,Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem ensemble_count {v : Word} (V : Both v) (w : Word) (a n : Nat) :
    (ensemble V w a n).length = (v.turns.length * w.turns.length) ^ n := by
  simp only [ensemble,List.length_map,streams_count,wheel,List.length_flatMap,
    List.length_replicate,List.map_const',List.sum_replicate_nat]

/-- Only the first n turn tickets matter. For these tickets the actual
draw may select any representative carrying the required free turn and
any representative of the appropriate locked class. -/
theorem actual_history {v : Word} (V : Both v) {a n : Nat} (ha : a < size v)
    (D : Nat → Draw v) {p : List Rotor} (len : p.length = n)
    (picks : ∀ k (h : k < p.length) i, i < size v → i%2 = 0 →
      letter v ((D k).pick i / 2) = p[k]) :
    (List.range (n+1)).map (fun j => (walk D a j).1.pos) = history V a n p := by
  have matchTo : ∀ k, k < n → Matched (D k) (tape V p k) := by
    intro k hk i j hi _ zi zj
    have hl : k < p.length := by omega
    rw [picks k hl i hi zi]
    simp only [tape,List.getElem?_eq_getElem hl,Option.getD_some,byTurn,slot,
      ite_eq_left zj,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact (V p[k]).choose_spec.symm
  have upto : ∀ t, t ≤ n → Sync v v (walk D a t).1 (walk (tape V p) a t).1 ∧
      (walk D a t).2 = (walk (tape V p) a t).2 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨⟨rfl,rfl,fun _ => rfl,fun _ h => False.elim (h ⟨rfl,rfl⟩)⟩,rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨H,eq⟩ := ih (by omega)
      have bound := used_le D a t
      simp only [walk]
      rw [← eq]
      refine ⟨tick_sync (walk_good D ha t) (walk_good (tape V p) ha t) H
        (matchTo _ (by omega)),?_⟩
      simp only [H.fresh_iff]
  apply List.map_congr_left
  intro j hj
  exact (upto j (Nat.le_of_lt_succ (List.mem_range.mp hj))).1.pos

/-- Concrete phase obstruction. The aligned presentation of RLLR is RRLL
started at index one, while RRLLLLRR is free at zero. -/
def shortPairs : Word := ⟨[.right,.left],by decide⟩
def longPairs : Word := ⟨[.right,.left,.left,.right],by decide⟩

theorem phase_obstruction :
    (walk (fun _ => slot shortPairs ⟨0,by decide⟩) 1 1).1.pos = ((1,0),.east) ∧
    (walk (fun _ => slot longPairs ⟨1,by decide⟩) 0 1).1.pos = ((-1,0),.west) := by
  decide

end TurmiteLean.Redraw
