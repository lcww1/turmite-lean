import Tables
import Miller
namespace Twelve

def mixCount (r : List Row) := (r.map mixed).sum
theorem addSum (a b : Row) : sum (a ++ b) = sum a + sum b := by
  simp [sum]

theorem lower (r : List Row) (ok : ∀ x ∈ r, x ∈ rooms) :
    999245 * (mixCount r : Int) ≤ sum r.flatten := by
  induction r with
  | nil => simp [mixCount,sum]
  | cons x r ih =>
    have a := roomBound x (ok _ (by simp))
    have b := ih fun y hy => ok y (by simp [hy])
    simp only [mixCount,List.map_cons,List.sum_cons,List.flatten_cons,addSum] at *
    omega

theorem upper (r : List Row) (ok : ∀ x ∈ r, x ∈ pairs) :
    sum r.flatten ≤ 0 := by
  induction r with
  | nil => simp [sum]
  | cons x r ih =>
    have a := pairBound x (ok _ (by simp))
    have b := ih fun y hy => ok y (by simp [hy])
    rw [List.flatten_cons,addSum]
    omega

theorem loose (l : Row) : sum l ≤ 8033054 * (l.length : Int) := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    have := oneBound x
    simp only [sum,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Projection onto the room and site views. A missing pair at the outer
    boundary may leave either or both slots in unmatched. -/
structure Patch (k : Nat) where
  live : List Row
  bonds : List Row
  unmatched : Row
  room : ∀ x ∈ live, x ∈ rooms
  bond : ∀ x ∈ bonds, x ∈ pairs
  perm : live.flatten.Perm (bonds.flatten ++ unmatched)
  shell : unmatched.length ≤ 224*k

theorem permSum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Int.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem count {k} (p : Patch k) : mixCount p.live + 169*k ≤ 1970*k := by
  have lo := lower p.live p.room
  have hi := upper p.bonds p.bond
  have a := loose p.unmatched
  have b := p.shell
  have eq : sum p.live.flatten = sum (p.bonds.flatten ++ p.unmatched) :=
    permSum (p.perm.map val)
  rw [eq,addSum] at lo
  omega

/-- Period with all site classes measured in the translation quotient.
The bound on mixed rooms is the vertical status-change count. -/
structure Strip where
  load : List Nat
  D : Nat
  positive : 0 < D
  records : (∀ n ∈ load, n ≤ 11) → ∃ p : Patch 0, D ≤ mixCount p.live

theorem twelve (s : Strip) : ∃ n ∈ s.load, 12 ≤ n := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,h⟩ := s.records fun n hn => Nat.le_of_not_gt (fun a => bad ⟨n,hn,a⟩)
  have := count p
  have := s.positive
  omega

/-- Finite-prefix projection. at5 and at12 count distinct sites.
near covers every exceptional room and its closed six-neighbourhood.
No weight, charge, or numerical score inequality is an input. -/
structure Frame (paint at5 at12 : Nat) where
  K : Nat
  patch : Patch K
  exceptions : K ≤ 2*paint + 2*at12 + 2
  near : Nat
  area : near ≤ 169*K
  cols : Nat
  rows : Nat
  box : at5 ≤ cols * rows
  vertical : cols ≤ mixCount patch.live + near
  horizontal : rows ≤ mixCount patch.live + near

theorem prefixBound {f a b} (p : Frame f a b) :
    a ≤ (1970 * (2*f+2*b+2))^2 := by
  have := p.exceptions
  have := p.area
  have := count p.patch
  have := p.vertical
  have := p.horizontal
  rw [Nat.pow_two]
  exact Nat.le_trans p.box (Nat.mul_le_mul (by omega) (by omega))

def Unbounded (a : Nat → Nat) := ∀ m, ∃ t, m < a t

theorem liftTwelve {a b : Nat → Nat} {f : Nat}
    (frames : ∀ t, Frame f (a t) (b t)) (u : Unbounded a) : Unbounded b := by
  intro m
  obtain ⟨t,h⟩ := u ((1970*(2*f+2*m+2))^2)
  refine ⟨t,?_⟩
  apply Nat.lt_of_not_ge
  intro le
  have g := prefixBound (frames t)
  have q : 1970*(2*f+2*b t+2) ≤ 1970*(2*f+2*m+2) := by omega
  exact (Nat.not_lt.mpr (Nat.le_trans g (Nat.pow_le_pow_left q 2))) h

/-- Under bounded fifth-site count the exceptional set stabilises,
and escape leaves only clean passages. This is the projection from
the physical read sequence to Miller's first-entry/unique-crossing data. -/
structure Escape where
  path : Miller.Path
  paint : Nat
  fifth : Nat → Nat
  twelfth : Nat → Nat
  frames : ∀ t, Frame paint (fifth t) (twelfth t)
  clean : ∀ m, (∀ t, fifth t ≤ m) → ∃ J, path.Clean J

theorem five (s : Escape) : Unbounded s.fifth := by
  intro m
  apply Classical.byContradiction
  intro bad
  obtain ⟨J,c⟩ := s.clean m fun t => Nat.le_of_not_gt fun e => bad ⟨t,e⟩
  exact s.path.noClean J c

theorem escapeTwelve (s : Escape) : Unbounded s.twelfth :=
  liftTwelve s.frames (five s)
end Twelve
#print axioms Miller.Path.noClean
#print axioms Twelve.twelve
#print axioms Twelve.prefixBound
#print axioms Twelve.escapeTwelve
