import Corner.Plane
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000

open HalfLap
variable {r : Cell → Rotor} {L : Nat}

theorem below (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j ≤ L/2) {x : Cell} (hx : x.2 < 0) :
    visits r j x = 0 := by
  induction j with
  | zero => exact visits_zero _ _
  | succ j ih =>
    have H := firstHalf C sym (j := j) (by omega)
    have e : x ≠ (follow r home j).1 := by rintro rfl; omega
    rw [C.visits_succ (by omega),ih (by omega), ite_eq_right e, Nat.add_zero]

theorem suffix (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j ≤ L) (x : Cell) :
    visits r (L-j) (mirror x) + visits r j x = passes r x := by
  induction j with
  | zero => rw [Nat.sub_zero,C.visits_full,passes_mirror C sym,visits_zero,Nat.add_zero]
  | succ j ih =>
    have H := ih (by omega)
    rw [show L-j=L-(j+1)+1 by omega,C.visits_succ (by omega)] at H
    rw [C.visits_succ (by omega)]
    have e : mirror x = (follow r home (L-(j+1))).1 ↔ x = (follow r home j).1 := by
      rw [cellsReverse C sym (j := j) (by omega),show L-(j+1)=L-1-j by omega]
      generalize (follow r home (L-1-j)).1 = z
      rcases x with ⟨x,y⟩; rcases z with ⟨u,v⟩
      simp [mirror]; omega
    simp only [e] at H
    omega

theorem upperDone (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {x : Cell} (hx : 0 ≤ x.2) {j : Nat} (hj : L/2 ≤ j) (jb : j ≤ L) :
    visits r j x = passes r x := by
  have H := suffix C sym jb x
  rw [below C sym (by have := evenLength C sym; omega)
    (by change -1-x.2 < 0; omega)] at H
  omega

theorem atMid (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = so) : j = L/2 := by
  have f := (fixedExactly C sym hj).mp (by rw [e]; rfl)
  rcases f with rfl|h
  · exact absurd e (by simp [follow,home,so,c])
  · exact h

theorem atEast (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = ea) : j < L/2 :=
  (upperIff C sym hj).mp (by rw [e]; decide)

theorem eastWest (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = we) :
    0 < j ∧ follow r home (L-j) = ea := by
  have H := reverseIndex C sym (j := j) (by omega)
  rw [e] at H
  refine ⟨?_,?_⟩
  · cases j with
    | zero => exact absurd e (by simp [follow,home,we,d])
    | succ => omega
  · rw [← mirrorPosition_twice (follow r home (L-j)),H]; rfl

theorem eastFromA (h : r a = .right) : next r home = ea := by
  change (neighbour a (Parity.turn (r a) .north),Parity.turn (r a) .north) = ea
  rw [h]; rfl
theorem eastFromDA (h : r a = .left) : next r da = ea := by
  change (neighbour a (Parity.turn (r a) .south),Parity.turn (r a) .south) = ea
  rw [h]; rfl
theorem southFromE (h : r b = .right) : next r ea = so := by
  change (neighbour b (Parity.turn (r b) .east),Parity.turn (r b) .east) = so
  rw [h]; rfl
theorem southFromW (h : r b = .left) : next r wb = so := by
  change (neighbour b (Parity.turn (r b) .west),Parity.turn (r b) .west) = so
  rw [h]; rfl

theorem wbLast (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = ea) (h : r b = .left) :
    ¬ Seen r j wb := by
  rintro ⟨i,hi,hiw⟩
  have mid := atMid C sym (j := i+1) (by omega) (by rw [follow,hiw,southFromW h])
  have := atEast C sym hj e
  omega

theorem wbFirst (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = ea) (h : r b = .right) :
    Seen r j wb ↔ OnContour r wb := by
  refine ⟨Seen.on, fun ho => ?_⟩
  obtain ⟨i,hi,hiw⟩ := C.index ho
  have hu := (upperIff C sym hi).mp (by rw [hiw]; decide)
  have je := atEast C sym hj e
  have mid := atMid C sym (j := j+1) (by have := evenLength C sym; omega)
    (by rw [follow,e,southFromE h])
  have ne : i ≠ j := by rintro rfl; rw [hiw] at e; exact absurd e (by simp [wb,ea])
  exact ⟨i,by omega,hiw⟩

theorem RRonly (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    (ha : r a = .right) (hb : r b = .right) :
    ¬ OnContour r da ∧ ¬ OnContour r wb := by
  have e : follow r home 1 = ea := eastFromA ha
  have l : 1 < L := by
    have := C.positive; have := evenLength C sym; omega
  have je := atEast C sym l e
  have mid := atMid C sym (j := 2) (by have := evenLength C sym; omega)
    (by rw [follow,e,southFromE hb])
  have key : ∀ p : Position, p.1.2 = 0 → OnContour r p → p = home ∨ p = ea := by
    intro p hp ho
    obtain ⟨i,hi,he⟩ := C.index ho
    have hu := (upperIff C sym hi).mp (by rw [he,hp]; decide)
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact Or.inl he.symm
    · exact Or.inr (he.symm.trans e)
  constructor
  · intro h; have := key da rfl h; simp [da,home,ea,a,b] at this
  · intro h; have := key wb rfl h; simp [wb,home,ea,b] at this

end TurmiteLean.EvenDilation.Corner

