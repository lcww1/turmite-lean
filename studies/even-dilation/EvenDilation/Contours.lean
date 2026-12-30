import EvenDilation.Defs

/-! # Contours: they are cycles, and how they use a cell (Lemma 1) -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

theorem turn_injective (a : Rotor) {h g : Side} (e : Parity.turn a h = Parity.turn a g) : h = g := by
  cases a <;> cases h <;> cases g <;> first | rfl | exact absurd e (by decide)

theorem neighbour_injective (s : Side) {x y : Cell} (e : neighbour x s = neighbour y s) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases s <;> simp only [neighbour, Prod.mk.injEq] at e ⊢ <;> omega

theorem next_injective (r : Cell → Rotor) {p q : Position} (e : next r p = next r q) : p = q := by
  have h2 := congrArg Prod.snd e
  have h1 := congrArg Prod.fst e
  simp only [next] at h1 h2
  rw [h2] at h1
  have hc := neighbour_injective _ h1
  rw [hc] at h2
  exact Prod.ext hc (turn_injective _ h2)

theorem flip_flip (p : Position) : flip (flip p) = p := by simp [flip]

theorem proper_home : Proper home := by simp [Proper, home]

/-- Every side of the grid is crossed in exactly one direction: of its two crossings, one is proper. -/
theorem one_direction (x : Cell) (s : Side) :
    Proper (x,s) ↔ ¬ Proper (neighbour x s.opposite, s.opposite) := by
  obtain ⟨a,b⟩ := x
  cases s <;> simp [Proper, neighbour, Side.opposite] <;> omega

theorem proper_flip {p : Position} (h : Proper p) : Proper (flip p) := by
  obtain ⟨x,s⟩ := p
  cases s <;> simpa [Proper, flip, Side.opposite] using h

theorem proper_next (r : Cell → Rotor) {p : Position} (h : Proper p) : Proper (next r p) := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  simp only [Proper, next] at h ⊢
  cases r (a,b) <;> cases s <;>
    simp [Parity.turn, Parity.turnLeft, Parity.turnRight, neighbour] at h ⊢ <;> omega

theorem follow_add (r : Cell → Rotor) (p : Position) (i j : Nat) :
    follow r p (i+j) = follow r (follow r p i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (next r) ih

theorem proper_follow (r : Cell → Rotor) (j : Nat) : Proper (follow r home j) := by
  induction j with
  | zero => exact proper_home
  | succ j ih => exact proper_next r ih

theorem OnContour.proper {r : Cell → Rotor} {p : Position} (h : OnContour r p) : Proper p := by
  obtain ⟨j,rfl⟩ := h
  exact proper_follow r j

/-- Equal sides at two times give a return to the first side. -/
theorem follow_cancel (r : Cell → Rotor) (p : Position) (i j : Nat)
    (e : follow r p i = follow r p (i+j)) : follow r p j = p := by
  induction i with
  | zero => simpa [follow] using e.symm
  | succ i ih =>
    apply ih
    rw [show i+1+j = (i+j)+1 by omega] at e
    exact next_injective r e

/-! ## Lemma 1 -/

/-- Where the letters agree on a cell and its neighbours, four steps go round one corner. -/
theorem small_loop (r : Cell → Rotor) (a : Rotor) (p : Position)
    (h : ∀ y : Cell, (y.1-p.1.1).natAbs ≤ 1 → (y.2-p.1.2).natAbs ≤ 1 → r y = a) :
    follow r p 4 = p := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  simp only at h
  have h0 := h (x,y) (by simp) (by simp)
  have hn := h (x,y+1) (by simp) (by simp only; omega)
  have hs := h (x,y-1) (by simp) (by simp only; omega)
  have he := h (x+1,y) (by simp only; omega) (by simp)
  have hw := h (x-1,y) (by simp only; omega) (by simp)
  have hne := h (x+1,y+1) (by simp only; omega) (by simp only; omega)
  have hnw := h (x-1,y+1) (by simp only; omega) (by simp only; omega)
  have hse := h (x+1,y-1) (by simp only; omega) (by simp only; omega)
  have hsw := h (x-1,y-1) (by simp only; omega) (by simp only; omega)
  cases a <;> cases s <;>
    simp [follow, next, Parity.turn, Parity.turnLeft, Parity.turnRight, neighbour, *]

/-- Coordinates from −M to M. -/
def coords (M : Nat) : List Int := (List.range (2*M+1)).map fun i : Nat => (i:Int) - (M:Int)

theorem mem_coords {M : Nat} {z : Int} (h : z.natAbs ≤ M) : z ∈ coords M := by
  exact List.mem_map.mpr ⟨(z+(M:Int)).toNat, List.mem_range.mpr (by omega), by omega⟩

def box (M : Nat) : List Position :=
  (coords M).flatMap fun a => (coords M).flatMap fun b =>
    [((a,b),.north), ((a,b),.east), ((a,b),.south), ((a,b),.west)]

theorem mem_box {M : Nat} {p : Position} (h1 : p.1.1.natAbs ≤ M) (h2 : p.1.2.natAbs ≤ M) : p ∈ box M := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  refine List.mem_flatMap.mpr ⟨a, mem_coords h1, List.mem_flatMap.mpr ⟨b, mem_coords h2, ?_⟩⟩
  cases s <;> simp

theorem bounded_list (S : List Cell) : ∃ B : Nat, ∀ x ∈ S, x.1.natAbs ≤ B ∧ x.2.natAbs ≤ B := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons x S ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B + x.1.natAbs + x.2.natAbs, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := hB y hy
      omega

/-- Lemma 1: if the letters are constant outside a finite set, every contour is a cycle. -/
theorem contour_closes (r : Cell → Rotor) (S : List Cell) (a : Rotor) (h : ∀ x, x ∉ S → r x = a)
    (p : Position) : ∃ n, 0 < n ∧ follow r p n = p := by
  apply Classical.byContradiction
  intro never
  have inj : ∀ i j, follow r p i = follow r p j → i = j := by
    intro i j e
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact never ⟨j-i, by omega, follow_cancel r p i (j-i) (by rw [e]; congr 1; omega)⟩
    · exact never ⟨i-j, by omega, follow_cancel r p j (i-j) (by rw [← e]; congr 1; omega)⟩
  obtain ⟨B,hB⟩ := bounded_list S
  by_cases inside : ∀ j, follow r p j ∈ box (B+1)
  · have nd : ((List.range ((box (B+1)).length+1)).map (follow r p)).Nodup :=
      List.Pairwise.map _ (fun i j hne he => hne (inj i j he)) List.nodup_range
    have bound := nd.length_le_of_subset (l₂ := box (B+1)) (by
      intro z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact inside j)
    simp only [List.length_map, List.length_range] at bound
    omega
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp inside
    have far : B+1 < (follow r p j).1.1.natAbs ∨ B+1 < (follow r p j).1.2.natAbs := by
      apply Classical.byContradiction
      intro hc
      exact hj (mem_box (by omega) (by omega))
    have loop := small_loop r a (follow r p j) (by
      intro y h1 h2
      apply h
      intro hy
      have := hB y hy
      omega)
    rw [← follow_add] at loop
    have := inj _ _ loop
    omega

/-! ## The period -/

theorem period_spec {r : Cell → Rotor} (h : ∃ n, 0 < n ∧ follow r home n = home) :
    0 < period r ∧ follow r home (period r) = home ∧
      ∀ j, 0 < j → j < period r → follow r home j ≠ home := by
  have spec := (exists_least_nat _ h).choose_spec
  have e : period r = (exists_least_nat _ h).choose := by simp only [period, dite_eq_left h]
  rw [← e] at spec
  exact ⟨spec.1.1, spec.1.2, fun j h0 hj hh => spec.2 j hj ⟨h0,hh⟩⟩

/-- A contour through `e₀` that closes, with its least period. -/
structure Closed (r : Cell → Rotor) (L : Nat) : Prop where
  positive : 0 < L
  back : follow r home L = home
  least : ∀ j, 0 < j → j < L → follow r home j ≠ home

namespace Closed
variable {r : Cell → Rotor} {L : Nat} (C : Closed r L)
include C

theorem distinct {i j : Nat} (hi : i < L) (hj : j < L) (e : follow r home i = follow r home j) : i = j := by
  apply Classical.byContradiction
  intro ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact C.least (j-i) (by omega) (by omega) (follow_cancel r home i (j-i) (by rw [e]; congr 1; omega))
  · exact C.least (i-j) (by omega) (by omega) (follow_cancel r home j (i-j) (by rw [← e]; congr 1; omega))

theorem back_mul (n : Nat) : follow r home (n*L) = home := by
  induction n with
  | zero => simp [follow]
  | succ n ih => rw [Nat.succ_mul, follow_add, ih, C.back]

/-- Every side of the contour is met in the first `L` steps. -/
theorem index {p : Position} (h : OnContour r p) : ∃ i, i < L ∧ follow r home i = p := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨j % L, Nat.mod_lt _ C.positive, ?_⟩
  have e : j = (j/L)*L + j%L := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j L).symm
  conv => rhs; rw [e, follow_add, C.back_mul]

theorem on_next {p : Position} : OnContour r (next r p) ↔ OnContour r p := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := C.index h
    cases i with
    | zero =>
      have pos := C.positive
      refine ⟨L-1, next_injective r ?_⟩
      rw [← e]
      change follow r home (L-1+1) = home
      rw [Nat.sub_add_cancel pos, C.back]
    | succ i => exact ⟨i, next_injective r e⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j+1, rfl⟩

end Closed

/-! ## Counting passes through a cell -/

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> omega
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases p : P
  · rw [ind_true p, ind_true (h p)]; exact Nat.le_refl _
  · rw [ind_false p]; exact Nat.zero_le _

/-- The side `p` is among the first `j` sides of the contour. -/
def Seen (r : Cell → Rotor) (j : Nat) (p : Position) : Prop := ∃ i, i < j ∧ follow r home i = p

theorem seen_succ {r : Cell → Rotor} {j : Nat} {p : Position} :
    Seen r (j+1) p ↔ Seen r j p ∨ follow r home j = p := by
  constructor
  · rintro ⟨i,hi,e⟩
    by_cases h : i = j
    · subst h; exact Or.inr e
    · exact Or.inl ⟨i, by omega, e⟩
  · rintro (⟨i,hi,e⟩ | e)
    · exact ⟨i, by omega, e⟩
    · exact ⟨j, by omega, e⟩

theorem Seen.on {r : Cell → Rotor} {j : Nat} {p : Position} (h : Seen r j p) : OnContour r p := by
  obtain ⟨i,_,e⟩ := h
  exact ⟨i,e⟩

theorem Closed.seen_iff {r : Cell → Rotor} {L : Nat} (C : Closed r L) {p : Position} :
    Seen r L p ↔ OnContour r p := ⟨Seen.on, C.index⟩

/-- The number of the first `j` sides that enter `x`. -/
noncomputable def visits (r : Cell → Rotor) (j : Nat) (x : Cell) : Nat :=
  ind (Seen r j (x,.north)) + ind (Seen r j (x,.east)) +
  ind (Seen r j (x,.south)) + ind (Seen r j (x,.west))

theorem visits_zero (r : Cell → Rotor) (x : Cell) : visits r 0 x = 0 := by
  have h : ∀ p, ind (Seen r 0 p) = 0 := fun p => ind_false (by rintro ⟨i,hi,_⟩; omega)
  simp [visits, h]

theorem Closed.visits_full {r : Cell → Rotor} {L : Nat} (C : Closed r L) (x : Cell) :
    visits r L x = passes r x := by
  simp only [visits, passes, C.seen_iff]

/-- Only the two entry sides of a cell count. -/
theorem four_to_two (P : Position → Prop) (proper : ∀ p, P p → Proper p) {p : Position} (hp : Proper p) :
    ind (P (p.1,.north)) + ind (P (p.1,.east)) + ind (P (p.1,.south)) + ind (P (p.1,.west)) =
      ind (P p) + ind (P (flip p)) := by
  obtain ⟨x,s⟩ := p
  have key : ∀ g, ¬ Proper (x,g) → ind (P (x,g)) = 0 := fun g h => ind_false fun hh => h (proper _ hh)
  cases s <;> simp only [flip, Side.opposite]
  · rw [key .east (by simp [Proper] at hp ⊢; omega), key .west (by simp [Proper] at hp ⊢; omega)]
    omega
  · rw [key .north (by simp [Proper] at hp ⊢; omega), key .south (by simp [Proper] at hp ⊢; omega)]
    omega
  · rw [key .east (by simp [Proper] at hp ⊢; omega), key .west (by simp [Proper] at hp ⊢; omega)]
    omega
  · rw [key .north (by simp [Proper] at hp ⊢; omega), key .south (by simp [Proper] at hp ⊢; omega)]
    omega

theorem visits_two (r : Cell → Rotor) (j : Nat) {p : Position} (hp : Proper p) :
    visits r j p.1 = ind (Seen r j p) + ind (Seen r j (flip p)) :=
  four_to_two (Seen r j) (fun _ h => h.on.proper) hp

theorem passes_two (r : Cell → Rotor) {p : Position} (hp : Proper p) :
    passes r p.1 = ind (OnContour r p) + ind (OnContour r (flip p)) :=
  four_to_two (OnContour r) (fun _ h => h.proper) hp

theorem exists_proper (x : Cell) : ∃ s, Proper (x,s) := by
  by_cases h : (x.1+x.2) % 2 = 0
  · exact ⟨.north, by simp [Proper, h]⟩
  · exact ⟨.east, by simp [Proper, h]⟩

/-- A contour enters a cell at most twice. -/
theorem passes_le_two (r : Cell → Rotor) (x : Cell) : passes r x ≤ 2 := by
  obtain ⟨s,hs⟩ := exists_proper x
  have := passes_two r hs
  have h1 := ind_le (OnContour r (x,s))
  have h2 := ind_le (OnContour r (flip (x,s)))
  simp only at this
  omega

theorem visits_mono (r : Cell → Rotor) {i j : Nat} (h : i ≤ j) (x : Cell) : visits r i x ≤ visits r j x := by
  have key : ∀ p, ind (Seen r i p) ≤ ind (Seen r j p) :=
    fun p => ind_mono fun ⟨a,ha,e⟩ => ⟨a, by omega, e⟩
  have a := key (x,.north)
  have b := key (x,.east)
  have c := key (x,.south)
  have d := key (x,.west)
  unfold visits
  omega

/-- Each step of a lap adds one visit, to the cell where the step is taken. -/
theorem Closed.visits_succ {r : Cell → Rotor} {L : Nat} (C : Closed r L) {j : Nat} (hj : j < L) (x : Cell) :
    visits r (j+1) x = visits r j x + if x = (follow r home j).1 then 1 else 0 := by
  have new : ¬ Seen r j (follow r home j) := by
    rintro ⟨i,hi,e⟩
    have := C.distinct (by omega) hj e
    omega
  by_cases hx : x = (follow r home j).1
  · subst hx
    have hp := proper_follow r j
    rw [visits_two r (j+1) hp, visits_two r j hp, ite_eq_left rfl, ind_false new,
      ind_true (seen_succ.mpr (Or.inr rfl))]
    have other : Seen r (j+1) (flip (follow r home j)) ↔ Seen r j (flip (follow r home j)) := by
      rw [seen_succ]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (congrArg Prod.snd h).symm (Side.opposite_ne _)
      · exact Or.inl
    rw [ind_congr other]
    omega
  · rw [ite_eq_right hx]
    have key : ∀ s, ind (Seen r (j+1) (x,s)) = ind (Seen r j (x,s)) := by
      intro s
      apply ind_congr
      rw [seen_succ]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (congrArg Prod.fst h).symm hx
      · exact Or.inl
    simp only [visits, key, Nat.add_zero]

end TurmiteLean.EvenDilation
