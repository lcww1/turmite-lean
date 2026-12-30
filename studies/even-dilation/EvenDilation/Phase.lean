import EvenDilation.EvenRuns

/-!
# Which initial phases preserve crossing counts?

All rotations use their literal state zero. The first switch detects the necessary
divisibility. For sufficiency we factor the literal word into aligned blocks.
-/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-- The word changes for the first time at index r, before wrapping. -/
structure FirstChange (u : Word) (r : Nat) : Prop where
  pos : 0 < r
  lt : r < u.turns.length
  before : ∀ j, j < r → letter u j = letter u 0
  switch : letter u r ≠ letter u 0

theorem firstChange_exists {u : Word} (mixed : ∃ j, j < u.turns.length ∧ letter u j ≠ letter u 0) :
    ∃ r, FirstChange u r := by
  obtain ⟨r,⟨lt,ne⟩,least⟩ := exists_least_nat _ mixed
  refine ⟨r, Nat.pos_of_ne_zero (fun eq => ne (by rw [eq])), lt, ?_, ne⟩
  exact fun j hj => Classical.byContradiction fun n => least j hj ⟨by omega, n⟩

/-- k times a fixed side labelling, added to the crossing history modulo 2k. -/
def CountsWith (u : Word) (k : Nat) (l : Position → Nat) : Prop :=
  ∀ t, 0 < t → pose (orbit u t) = home → ∀ p, Proper p →
    let q := next (shown u (orbit u t)) p
    (crossings (orbit u) q t + k * l q) % (2*k) = (crossings (orbit u) p t + k * l p) % (2*k)

def corner (a : Rotor) (j : Nat) := follow (fun _ => a) home j

/-- A single physical move from a known reading. -/
theorem move_from {u : Word} {t i : Nat} {p : Position} {a : Rotor}
    (pos : pose (orbit u t) = p) (read : (orbit u t).symbols p.1 = i)
    (turn : letter u i = a) (lt : i+1 < u.turns.length) :
    pose (orbit u (t+1)) = next (fun _ => a) p ∧
    ∀ x, (orbit u (t+1)).symbols x = if x = p.1 then i+1 else (orbit u t).symbols x := by
  have h := congrArg Prod.fst pos
  have d := congrArg Prod.snd pos
  simp only [pose] at h d
  simp only [pose, orbit, step, State.read, h, d, read, Nat.mod_eq_of_lt lt, next, ← turn, letter, implies_true, and_self]

/-- While the opening letter lasts the same four cells are incremented once per circuit. -/
theorem first_circuits {u : Word} {r : Nat} (h : FirstChange u r)
    (a b : Rotor) (ha : letter u 0 = a) (hb : letter u r = b) (i : Nat) (hi : i ≤ r) :
    pose (orbit u (4*i)) = home ∧
    (∀ j, j < 4 → (orbit u (4*i)).symbols (corner a j).1 = i) ∧
    crossings (orbit u) home (4*i) = i ∧ crossings (orbit u) (corner b 1) (4*i) = 0 := by
  have diff : a ≠ b := fun e => h.switch (hb.trans (e.symm.trans ha.symm))
  have geom : (corner a 0).1 ≠ (corner a 1).1 ∧ (corner a 0).1 ≠ (corner a 2).1 ∧
      (corner a 0).1 ≠ (corner a 3).1 ∧ (corner a 1).1 ≠ (corner a 2).1 ∧
      (corner a 1).1 ≠ (corner a 3).1 ∧ (corner a 2).1 ≠ (corner a 3).1 ∧
      corner a 1 ≠ home ∧ corner a 2 ≠ home ∧ corner a 3 ≠ home ∧ corner a 4 = home := by
    cases a <;> decide
  obtain ⟨h01,h02,h03,h12,h13,h23,p1,p2,p3,p4⟩ := geom
  have other : corner a 1 ≠ corner b 1 ∧ corner a 2 ≠ corner b 1 ∧
      corner a 3 ≠ corner b 1 ∧ home ≠ corner b 1 := by
    cases a <;> cases b <;> first | exact absurd rfl diff | decide
  obtain ⟨q1,q2,q3,q4⟩ := other
  induction i with
  | zero => exact ⟨rfl,fun _ _ => rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨pos,paint,n,m⟩ := ih (by omega)
    have turn := (h.before i hi).trans ha
    have lt := Nat.lt_of_le_of_lt hi h.lt
    have start : pose (orbit u (4*i)) = corner a 0 := pos
    obtain ⟨e1,s1⟩ := move_from start (paint 0 (by decide)) turn lt
    change pose _ = corner a 1 at e1
    obtain ⟨e2,s2⟩ := move_from e1 (i := i) (by rw [s1, ite_eq_right (Ne.symm h01), paint 1 (by decide)]) turn lt
    change pose _ = corner a 2 at e2
    obtain ⟨e3,s3⟩ := move_from e2 (i := i) (by
      rw [s2, ite_eq_right (Ne.symm h12), s1, ite_eq_right (Ne.symm h02), paint 2 (by decide)]) turn lt
    change pose _ = corner a 3 at e3
    obtain ⟨e4,s4⟩ := move_from e3 (i := i) (by
      rw [s3, ite_eq_right (Ne.symm h23), s2, ite_eq_right (Ne.symm h13), s1, ite_eq_right (Ne.symm h03),
        paint 3 (by decide)]) turn lt
    change pose _ = corner a 4 at e4
    rw [p4] at e4
    rw [Nat.mul_succ]
    refine ⟨e4, ?_, ?_, ?_⟩
    · intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
        simp only [s4,s3,s2,s1,h01,h02,h03,h12,h13,h23,ite_true,ite_false]
    · simp only [crossings,e4,e3,e2,e1,p1,p2,p3,ite_true,ite_false,Nat.add_zero,n]
    · simp only [crossings,e4,e3,e2,e1,q1,q2,q3,q4,ite_false,Nat.add_zero,m]

theorem first_switch {u : Word} {r : Nat} (h : FirstChange u r) :
    pose (orbit u (4*r)) = home ∧ crossings (orbit u) home (4*r) = r ∧
    crossings (orbit u) (next (shown u (orbit u (4*r))) home) (4*r) = 0 := by
  obtain ⟨pos,paint,n,m⟩ := first_circuits h _ _ rfl rfl r (Nat.le_refl _)
  have c : shown u (orbit u (4*r)) home.1 = letter u r :=
    congrArg (letter u) (paint 0 (by decide))
  refine ⟨pos,n,?_⟩
  unfold next
  rw [c]
  exact m

/-- All changes share the phase of the first change. -/
theorem blocks_at_phase {u : Word} {r g d : Nat} (h : FirstChange u r) (runs : RunsDivisible g u)
    (hd : 0 < d) (dg : d ∣ g) (dr : d ∣ r) : ∃ v, u = dilate v d hd := by
  have pr := h.pos
  have lr := h.lt
  have first : cyclic u (r-1) ≠ cyclic u (r-1+1) := by
    rw [Nat.sub_add_cancel pr, cyclic_of_lt _ (by omega), cyclic_of_lt _ lr, h.before _ (by omega)]
    exact Ne.symm h.switch
  apply dilate_of_boundaries hd (Nat.dvd_trans dg runs.1)
  intro j ch
  rcases Nat.le_total j (r-1) with le | le
  · have b := changes_apart runs (r-1-j) j ch (by
      rw [show j+(r-1-j)=r-1 by omega]; exact first)
    have a := Nat.dvd_sub dr (Nat.dvd_trans dg b)
    rwa [show r-(r-1-j) = j+1 by omega] at a
  · have b := changes_apart runs (j-(r-1)) (r-1) first (by
      rw [show r-1+(j-(r-1))=j by omega]; exact ch)
    have a := Nat.dvd_add dr (Nat.dvd_trans dg b)
    rwa [show r+(j-(r-1)) = j+1 by omega] at a

theorem contracted_even {v : Word} (k : Nat) (hk : 0 < k)
    (runs : RunsDivisible (2*k) (dilate v k hk)) : EvenRuns v := by
  have len := runs.1
  rw [length_dilate, Nat.mul_comm 2 k] at len
  have ch : ∀ j, cyclic v j ≠ cyclic v (j+1) →
      cyclic (dilate v k hk) (k*j+(k-1)) ≠ cyclic (dilate v k hk) (k*j+(k-1)+1) := by
    intro j hj
    rw [show k*j+(k-1)+1 = k*(j+1) by rw [Nat.mul_succ]; omega]
    simp only [cyclic, length_dilate, letter_dilate, Nat.mod_mul_right_div_self, Nat.mul_add_div hk,
      Nat.div_eq_of_lt (show k-1 < k by omega), Nat.add_zero, Nat.mul_div_cancel_left _ hk]
    exact hj
  refine ⟨Nat.dvd_of_mul_dvd_mul_left hk len, ?_⟩
  intro i j lt hi hj _
  have a := changes_apart runs (k*(j-i)) _ (ch i hi) (by
    rw [show k*i+(k-1)+k*(j-i) = k*j+(k-1) by
      have e := Nat.mul_le_mul_left k (show i ≤ j by omega)
      rw [Nat.mul_sub_left_distrib]; omega]
    exact ch j hj)
  rw [Nat.mul_comm 2 k] at a
  exact Nat.dvd_of_mul_dvd_mul_left hk a

/-- Exact criterion for the uncorrected count, for a mixed word. -/
theorem plain_iff {u : Word} {r k : Nat} (hk : 0 < k) (runs : RunsDivisible (2*k) u)
    (h : FirstChange u r) : CountsWith u k (fun _ => 0) ↔ 2*k ∣ r := by
  constructor
  · intro H
    obtain ⟨pos,n,m⟩ := first_switch h
    have p := h.pos
    have a := H (4*r) (by omega) pos home proper_home
    simp only [n,m,Nat.mul_zero,Nat.add_zero,Nat.zero_mod] at a
    exact Nat.dvd_of_mod_eq_zero a.symm
  · intro dr
    obtain ⟨v,rfl⟩ := blocks_at_phase h runs (by omega) (Nat.dvd_refl _) dr
    intro t _ ht p hp
    simp only [Nat.mul_zero,Nat.add_zero]
    exact count_mod_blank v k hk t ht p hp

/-- Exact criterion for any correction by k times a fixed labelling.
    When it works, the zero label or a corner label suffices. -/
theorem corrected_iff {u : Word} {r k : Nat} (hk : 0 < k) (runs : RunsDivisible (2*k) u)
    (h : FirstChange u r) : (∃ l, CountsWith u k l) ↔ k ∣ r := by
  constructor
  · rintro ⟨l,H⟩
    obtain ⟨pos,n,m⟩ := first_switch h
    have p := h.pos
    have a := H (4*r) (by omega) pos home proper_home
    dsimp only at a
    rw [m,n] at a
    have b := congrArg (fun x => x % k) a
    simp only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2),Nat.add_mul_mod_self_left,Nat.zero_mod] at b
    exact Nat.dvd_of_mod_eq_zero b.symm
  · intro dr
    obtain ⟨v,rfl⟩ := blocks_at_phase h runs hk (Nat.dvd_mul_left k 2) dr
    obtain ⟨l,_,H⟩ := count_mod_shifted (contracted_even k hk runs)
    exact ⟨l, fun t _ ht p hp => H k hk t ht p hp⟩

/-- The characterisation remains exact with just the two kinds of bit labels from the proof. -/
theorem bit_correction_iff {u : Word} {r k : Nat} (hk : 0 < k) (runs : RunsDivisible (2*k) u)
    (h : FirstChange u r) :
    (∃ l, (l = (fun _ => 0) ∨ ∃ a, l = cornerLabel a) ∧
      (∀ p, l p < 2) ∧ CountsWith u k l) ↔ k ∣ r := by
  constructor
  · rintro ⟨l,_,_,H⟩
    exact (corrected_iff hk runs h).mp ⟨l,H⟩
  · intro dr
    obtain ⟨v,rfl⟩ := blocks_at_phase h runs hk (Nat.dvd_mul_left k 2) dr
    obtain ⟨l,kind,H⟩ := count_mod_shifted (contracted_even k hk runs)
    refine ⟨l, kind, ?_, fun t _ ht p hp => H k hk t ht p hp⟩
    intro p
    rcases kind with rfl | ⟨a,rfl⟩
    · exact Nat.zero_lt_succ 1
    · unfold cornerLabel
      omega

end TurmiteLean.EvenDilation
