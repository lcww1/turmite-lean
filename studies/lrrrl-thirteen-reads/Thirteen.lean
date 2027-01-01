import Std

/- The finite accounting step. The hypotheses on real trajectories
   and the enumeration of room and cell records are external. -/
namespace Thirteen

structure Room where
  port : List Int
  side : List Int
  mixed : Bool

def charge (r : Room) : Int := if r.mixed then 499006 else 0

def valid (r : Room) : Prop := charge r ≤ r.port.sum + r.side.sum

def blocks (width : Nat) (bs : List (List Int)) : Prop :=
  ∀ b ∈ bs, b.length = width ∧ b.sum ≤ 0

theorem blocks_nonpos (n : Nat) (bs : List (List Int)) (h : blocks n bs) :
    bs.flatten.sum ≤ 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have a := (h b (by simp)).2
    have c := ih (fun d hd => h d (by simp [hd]))
    simp only [List.flatten_cons, List.sum_append]
    omega

theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem rooms_bound (rs : List Room) (h : ∀ r ∈ rs, valid r) :
    (rs.map charge).sum ≤ (rs.flatMap Room.port).sum + (rs.flatMap Room.side).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have a := h r (by simp)
    have b := ih (fun s m => h s (by simp [m]))
    unfold valid at a
    simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons]
    omega

structure Projection where
  rooms : List Room
  sites : List (List Int)
  cells : List (List Int)
  mixed : 0 < (rooms.map charge).sum
  room_ok : ∀ r ∈ rooms, valid r
  port_perm : (rooms.flatMap Room.port).Perm sites.flatten
  side_perm : (rooms.flatMap Room.side).Perm cells.flatten
  site_ok : blocks 2 sites
  cell_ok : blocks 4 cells

theorem impossible (p : Projection) : False := by
  have h := rooms_bound p.rooms p.room_ok
  rw [perm_sum p.port_perm, perm_sum p.side_perm] at h
  have a := blocks_nonpos 2 p.sites p.site_ok
  have b := blocks_nonpos 4 p.cells p.cell_ok
  have c := p.mixed
  omega

theorem thirteen (load : Nat) (project : load ≤ 12 → Nonempty Projection) :
    13 ≤ load := by
  by_cases h : load ≤ 12
  · obtain ⟨p⟩ := project h
    exact False.elim (impossible p)
  · omega

theorem shell (M K : Nat)
    (h : (499006 : Int) * ((M : Int) - 169 * (K : Int)) ≤
          224 * (4254936 + 215000) * (K : Int)) :
    M ≤ 2176 * K := by
  omega

theorem frequency (D M H K : Nat) (lower : D ≤ M) (exceptional : K ≤ 2 * H)
    (h : M ≤ 2176 * K) : D ≤ 4352 * H := by
  omega

end Thirteen

namespace Thirteen

/-- Measured on prefixes. The projection supplies geometric counting
    bounds, the two shell budgets, and the five-read premise. -/
structure Prefixes where
  paint : Nat
  five : Nat → Nat
  thirteenCount : Nat → Nat
  mixed : Nat → Nat
  exceptional : Nat → Nat
  chargeSeen : Nat → Int
  cover : ∀ t, exceptional t ≤ 2 * paint + 2 * thirteenCount t + 2
  square : ∀ t, five t ≤ mixed t * mixed t
  lower : ∀ t, 499006 * ((mixed t : Int) - 169 * (exceptional t : Int)) ≤ chargeSeen t
  upper : ∀ t, chargeSeen t ≤ 224 * (4254936 + 215000) * (exceptional t : Int)

theorem prefixBound (p : Prefixes) (t : Nat) :
    p.five t ≤ (2176 * (2 * p.paint + 2 * p.thirteenCount t + 2)) ^ 2 := by
  have a := shell _ _ (Int.le_trans (p.lower t) (p.upper t))
  have b := Nat.le_trans a (Nat.mul_le_mul_left _ (p.cover t))
  rw [Nat.pow_two]
  exact Nat.le_trans (p.square t) (Nat.mul_le_mul b b)

theorem unbounded (p : Prefixes) (five : ∀ n, ∃ t, n < p.five t) :
    ∀ n, ∃ t, n < p.thirteenCount t := by
  intro n
  obtain ⟨t,ht⟩ := five ((2176 * (2 * p.paint + 2 * n + 2)) ^ 2)
  refine ⟨t, ?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have b : 2176 * (2 * p.paint + 2 * p.thirteenCount t + 2) ≤
           2176 * (2 * p.paint + 2 * n + 2) := by omega
  have a := prefixBound p t
  rw [Nat.pow_two] at ht a
  exact (Nat.not_lt.mpr (Nat.le_trans a (Nat.mul_le_mul b b))) ht
end Thirteen
#print axioms Thirteen.thirteen
#print axioms Thirteen.frequency
#print axioms Thirteen.unbounded
