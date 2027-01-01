import SharpRows
import Layer
open AtlasBridge.Boundary

/- Adapted from Josh Miller's SepFollow.lean (MIT).
   A crossing pays 31/13. Count reads where both incident active rooms are inside.
   Entering gives a reserve of 13 extra units, released by the next exit. -/
set_option autoImplicit false

open Finset

namespace WordAnt.Sharp

variable {n : ℕ} [NeZero n]

/-! ## What the marks mean -/

/-- What a mark of kind `v ≤ 3` says of a site: `x` is whether it is ajar, `r` that its next letter is R. -/
def Mark (v : ℕ) (x : Bool) (r : Prop) : Prop :=
  v = 0 ∨ (v = 1 ∧ x = false) ∨ (v = 2 ∧ x = true) ∨ (v = 3 ∧ x = false ∧ r)

def On (W : Word n) (s : State n) (z : Site) (v : ℕ) : Prop :=
  Mark v (ajar W s z) (W (s.phase z) = .R)

/-- The room in the slot `(i, j)` of an ant at `y` with heading `f`. -/
def slot (y : Site) (f : Dir) (i j : ℤ) : Site := rightRoom (loc y f i j) f

/-- What the mark `w` says of the state `s` for an ant that came into its room at `y` with heading `f`. -/
def Says (W : Word n) (s : State n) (S : Set Site) (y : Site) (f : Dir) (w : ℕ) : Prop :=
  (w % 8 ≤ 3 → On W s (loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32)) (w % 8)) ∧
    (w % 8 = 4 → slot y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) ∈ S) ∧
    (w % 8 = 5 → slot y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) ∉ S)

theorem has_mem {l : List ℕ} {x : ℕ} (h : has l x = true) : x ∈ l := by
  induction l with
  | nil => simp [has] at h
  | cons y l ih =>
    simp only [has, cond_eq_ite] at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem bit_of {v : ℕ} {x : Bool} {r : Prop} (h : Mark v x r) (h0 : v ≠ 0) : bit v = x := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
  · exact absurd h h0
  · rfl
  · rfl
  · rfl

theorem lab_of (p x : Bool) (r : Prop) (h : (p ^^ x) = true) : Mark (lab p) x r := by
  cases p <;> cases x <;> simp_all [lab, Mark]

/-- The marks `m` of the corners are true. -/
def Knows (W : Word n) (s : State n) (y : Site) (f : Dir) (m : Corners) : Prop :=
  ∀ k, On W s (corner y f k) (m.get k)

theorem get_set (m : Corners) (v : ℕ) (k l : Pos) : (m.set v k).get l = if l = k then v else m.get l := by
  cases k <;> cases l <;> simp [Corners.set, Corners.get]

/-- With an odd number of ajar corners `close` leads to marks that are true. -/
theorem close_ok {W : Word n} {s : State n} {y : Site} {f : Dir} {m : Corners} (h : Knows W s y f m)
    (o : (ajar W s (corner y f .a) ^^ ajar W s (corner y f .b) ^^ ajar W s (corner y f .c) ^^
      ajar W s (corner y f .d)) = true) : ∃ m', close m = some m' ∧ Knows W s y f m' := by
  have ha := h .a; have hb := h .b; have hc := h .c; have hd := h .d
  simp only [Corners.get, On] at ha hb hc hd
  have beq0 : ∀ v : ℕ, v.beq 0 = decide (v = 0) := fun v => by cases v <;> rfl
  have b0 : bit 0 = false := rfl
  have put : ∀ k v, On W s (corner y f k) v → Knows W s y f (m.set v k) := by
    intro k v hv l; rw [get_set]; split_ifs with e
    · rw [e]; exact hv
    · exact h l
  unfold close
  simp only [beq0, cond_eq_ite, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs with a1 a2 a3 a4 a5 a6 a7 a8
  · exact ⟨_, rfl, h⟩
  · push Not at a2
    refine ⟨_, rfl, put _ _ (lab_of _ _ _ ?_)⟩
    rw [a1, b0, bit_of hb a2.1.1, bit_of hc a2.1.2, bit_of hd a2.2]
    revert o
    generalize ajar W s (corner y f .a) = p; generalize ajar W s (corner y f .b) = q
    generalize ajar W s (corner y f .c) = r; generalize ajar W s (corner y f .d) = t
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  · exact ⟨_, rfl, h⟩
  · push Not at a4
    refine ⟨_, rfl, put _ _ (lab_of _ _ _ ?_)⟩
    rw [a3, b0, bit_of ha a1, bit_of hc a4.1, bit_of hd a4.2]
    revert o
    generalize ajar W s (corner y f .a) = p; generalize ajar W s (corner y f .b) = q
    generalize ajar W s (corner y f .c) = r; generalize ajar W s (corner y f .d) = t
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  · exact ⟨_, rfl, h⟩
  · refine ⟨_, rfl, put _ _ (lab_of _ _ _ ?_)⟩
    rw [a5, b0, bit_of ha a1, bit_of hb a3, bit_of hd a6]
    revert o
    generalize ajar W s (corner y f .a) = p; generalize ajar W s (corner y f .b) = q
    generalize ajar W s (corner y f .c) = r; generalize ajar W s (corner y f .d) = t
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  · refine ⟨_, rfl, put _ _ (lab_of _ _ _ ?_)⟩
    rw [a7, b0, bit_of ha a1, bit_of hb a3, bit_of hc a5]
    revert o
    generalize ajar W s (corner y f .a) = p; generalize ajar W s (corner y f .b) = q
    generalize ajar W s (corner y f .c) = r; generalize ajar W s (corner y f .d) = t
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  · exact ⟨_, rfl, h⟩
  · exfalso; apply a8
    rw [bit_of ha a1, bit_of hb a3, bit_of hc a5, bit_of hd a7]; exact o

/-! ## Places, seen from the old room and from the new one -/

theorem loc_inj {y : Site} {f : Dir} {i j i' j' : ℤ} (h : loc y f i j = loc y f i' j') :
    i = i' ∧ j = j' := by
  revert h; cases f <;> simp only [loc, along, turn, Prod.ext_iff] <;> intro h <;> constructor <;> omega

theorem corner_inj {y : Site} {f : Dir} {k l : Pos} (h : corner y f k = corner y f l) : k = l := by
  cases k <;> cases l <;> first | rfl | (exfalso; have := loc_inj h; omega)

/-- A slot seen after an L at the corner `k`, as a slot seen on coming into the room before. -/
def before (k : Pos) (i j : ℤ) : ℤ × ℤ :=
  match k with | .a => (j - 1, -i) | .b => (1 + i, j - 1) | .c => (2 - j, 1 + i) | .d => (-i, 2 - j)

/-- The same for the slot of a room. -/
def beforeRoom (k : Pos) (i j : ℤ) : ℤ × ℤ :=
  match k with | .a => (j - 1, -i - 1) | .b => (i + 1, j - 1) | .c => (1 - j, i + 1) | .d => (-i - 1, 1 - j)

theorem loc_before (y : Site) (f : Dir) (k : Pos) (i j : ℤ) :
    loc (ahead (corner y f k) (turn .L (facing f k))) (turn .L (facing f k)) i j =
      loc y f (before k i j).1 (before k i j).2 := by
  cases k <;> cases f <;> simp only [corner, facing, before, loc, along, turn, ahead, Prod.ext_iff] <;>
    constructor <;> ring

theorem slot_before (y : Site) (f : Dir) (k : Pos) (i j : ℤ) :
    slot (ahead (corner y f k) (turn .L (facing f k))) (turn .L (facing f k)) i j =
      slot y f (beforeRoom k i j).1 (beforeRoom k i j).2 := by
  cases k <;> cases f <;>
    simp only [slot, corner, facing, beforeRoom, loc, along, turn, ahead, rightRoom, Prod.ext_iff] <;>
    constructor <;> ring

theorem slot_zero (y : Site) (f : Dir) : slot y f 0 0 = rightRoom y f := by simp [slot, loc]

/-- The slot of the room across the corner `k`. -/
def acrossSlot : Pos → ℤ × ℤ | .a => (-1, -1) | .b => (1, -1) | .c => (1, 1) | .d => (-1, 1)

theorem slot_across (y : Site) (f : Dir) (k : Pos) :
    rightRoom (ahead (corner y f k) (turn .L (facing f k))) (turn .L (facing f k)) =
      slot y f (acrossSlot k).1 (acrossSlot k).2 := by
  cases k <;> cases f <;>
    simp only [slot, corner, facing, acrossSlot, loc, along, turn, ahead, rightRoom, Prod.ext_iff] <;>
    constructor <;> first | trivial | ring

/-! ## In the middle of a stay -/

/-- The ant came into its room, a room of `S`, at `y` with heading `f`, and is now at the corner `k`. The marks
`m` of the corners are true, and so are those marks of the list that are not about a corner. -/
structure At (W : Word n) (s : State n) (S : Set Site) (known : List ℕ) (y : Site) (f : Dir) (k : Pos)
    (m : Corners) : Prop where
  site : s.site = corner y f k
  dir : s.dir = facing f k
  home : rightRoom y f ∈ S
  marks : Knows W s y f m
  list : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
    ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l)

theorem At.room_eq {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir} {k : Pos}
    {m : Corners} (h : At W s S known y f k m) : rightRoom s.site s.dir = rightRoom y f := by
  rw [h.site, h.dir, room_corner]

/-- In an uncharged room an odd number of corners are ajar. -/
theorem At.odd {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir} {k : Pos}
    {m : Corners} (h : At W s S known y f k m) (hu : Uncharged W s (rightRoom s.site s.dir)) :
    (ajar W s (corner y f .a) ^^ ajar W s (corner y f .b) ^^ ajar W s (corner y f .c) ^^
      ajar W s (corner y f .d)) = true := by
  have o := hu.2
  rw [ite_eq_left rfl, h.room_eq, ajar_corners] at o
  revert o
  generalize ajar W s (corner y f .a) = p; generalize ajar W s (corner y f .b) = q
  generalize ajar W s (corner y f .c) = r; generalize ajar W s (corner y f .d) = t
  cases p <;> cases q <;> cases r <;> cases t <;> decide

/-- A read changes nothing at the other sites. -/
theorem on_step {W : Word n} (he : Even (lefts W n)) {s : State n} {z : Site} (hz : z ≠ s.site) {v : ℕ}
    (h : On W s z v) : On W (step W s) z v := by
  unfold On at *
  rw [ajar_step W he, step_phase, ite_eq_right hz]
  simpa [hz] using h

theorem At.list_step {W : Word n} (he : Even (lefts W n)) {s : State n} {S : Set Site} {known : List ℕ}
    {y : Site} {f : Dir} {k : Pos} {m : Corners} (h : At W s S known y f k m) : ∀ w ∈ known,
      Says W (step W s) S y f w ∨ (w % 8 ≤ 3 ∧
        ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l) := by
  intro w hw
  rcases h.list w hw with c | c
  · by_cases e : loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = s.site
    · by_cases v : w % 8 ≤ 3
      · exact Or.inr ⟨v, k, by rw [e, h.site]⟩
      · exact Or.inl ⟨fun a => absurd a v, c.2⟩
    · exact Or.inl ⟨fun a => on_step he e (c.1 a), c.2⟩
  · exact Or.inr c

/-- After a read at the corner `k`, new marks that agree with the old ones elsewhere are true. -/
theorem At.marks_step {W : Word n} (he : Even (lefts W n)) {s : State n} {S : Set Site} {known : List ℕ}
    {y : Site} {f : Dir} {k : Pos} {m m1 : Corners} (h : At W s S known y f k m) (h1 : Knows W s y f m1)
    {v : ℕ} (hv : On W (step W s) s.site v) : Knows W (step W s) y f (m1.set v k) := by
  intro l
  rw [get_set]
  split_ifs with e
  · rw [e, ← h.site]; exact hv
  · exact on_step he (by rw [h.site]; exact fun c => e (corner_inj c)) (h1 l)

/-! ## The look-ups -/

theorem serves_ok {w v : ℕ} {x : Bool} {r : Prop} (h : serves w v = true) (m : Mark w x r) : Mark v x r := by
  simp only [serves, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact m
  · have h1 := Nat.eq_of_beq_eq_true h1; have h2 := Nat.eq_of_beq_eq_true h2
    subst h1; subst h2
    rcases m with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

/-- What the list says of a slot that is no corner. -/
theorem has_site {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l))
    {v a b : ℕ} (hv : v ≤ 3) (hb : b < 64) (hc : ∀ l, loc y f ((a : ℤ) - 32) ((b : ℤ) - 32) ≠ corner y f l)
    (h : has known ((a * 64 + b) * 8 + v) = true) : On W s (loc y f ((a : ℤ) - 32) ((b : ℤ) - 32)) v := by
  have e1 : ((a * 64 + b) * 8 + v) % 8 = v := by omega
  have e2 : ((a * 64 + b) * 8 + v) / 8 % 64 = b := by omega
  have e3 : ((a * 64 + b) * 8 + v) / 512 = a := by omega
  rcases hl _ (has_mem h) with c | ⟨-, l, c⟩
  · have := c.1 (by omega)
    rwa [e1, e2, e3] at this
  · rw [e2, e3] at c; exact absurd c (hc l)

theorem site_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    {m : Corners} (hm : Knows W s y f m)
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l))
    {v a b : ℕ} (hv : v ≤ 3) (hb : b < 64) (h : siteKnown known m v a b = true) :
    On W s (loc y f ((a : ℤ) - 32) ((b : ℤ) - 32)) v := by
  unfold siteKnown at h
  simp only [cond_eq_ite] at h
  have at_corner : ∀ (k : Pos) (i j : ℤ), corner y f k = loc y f i j → (a : ℤ) - 32 = i → (b : ℤ) - 32 = j →
      serves (m.get k) v = true → On W s (loc y f ((a : ℤ) - 32) ((b : ℤ) - 32)) v := by
    intro k i j e1 e2 e3 e4
    rw [e2, e3, ← e1]; exact serves_ok e4 (hm k)
  split_ifs at h with c1 c2 c3 c4
  · have := Nat.eq_of_beq_eq_true c1; exact at_corner .a 0 0 rfl (by omega) (by omega) h
  · have := Nat.eq_of_beq_eq_true c2; exact at_corner .b 1 0 rfl (by omega) (by omega) h
  · have := Nat.eq_of_beq_eq_true c3; exact at_corner .c 1 1 rfl (by omega) (by omega) h
  · have := Nat.eq_of_beq_eq_true c4; exact at_corner .d 0 1 rfl (by omega) (by omega) h
  · have no : ∀ x y : ℕ, ¬ x.beq y = true → x ≠ y := fun x y h e => h (by rw [e]; exact Nat.beq_refl y)
    have c1 := no _ _ c1; have c2 := no _ _ c2; have c3 := no _ _ c3; have c4 := no _ _ c4
    have hc : ∀ l, loc y f ((a : ℤ) - 32) ((b : ℤ) - 32) ≠ corner y f l := by
      intro l e
      cases l <;> have := loc_inj e <;> omega
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h⟩
    · exact has_site hl hv hb hc h
    · have h1 := Nat.eq_of_beq_eq_true h1; subst h1
      exact serves_ok (w := 3) rfl (has_site hl (by omega) hb hc h)

theorem room_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    (h0 : rightRoom y f ∈ S)
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l))
    {v a b : ℕ} (hv : 3 < v) (hv' : v < 8) (hb : b < 64) (h : roomKnown known v a b = true) :
    (v = 4 → slot y f ((a : ℤ) - 32) ((b : ℤ) - 32) ∈ S) ∧
      (v = 5 → slot y f ((a : ℤ) - 32) ((b : ℤ) - 32) ∉ S) := by
  simp only [roomKnown, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | h
  · have h1 := Nat.eq_of_beq_eq_true h1; have h2 := Nat.eq_of_beq_eq_true h2
    have e1 : (a : ℤ) - 32 = 0 := by omega
    have e2 : (b : ℤ) - 32 = 0 := by omega
    rw [e1, e2, slot_zero]
    exact ⟨fun _ => h0, fun c => by omega⟩
  · have e1 : ((a * 64 + b) * 8 + v) % 8 = v := by omega
    have e2 : ((a * 64 + b) * 8 + v) / 8 % 64 = b := by omega
    have e3 : ((a * 64 + b) * 8 + v) / 512 = a := by omega
    rcases hl _ (has_mem h) with c | ⟨c, -⟩
    · have := c.2; rwa [e1, e2, e3] at this
    · omega

theorem moved {P : ℤ → ℤ → Prop} {i j i' j' : ℤ} (hi : i = i') (hj : j = j') (h : P i j) : P i' j' := by
  subst hi; subst hj; exact h

/-- What `holds` says of a mark after an L is true. -/
theorem holds_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    {m : Corners} (hm : Knows W s y f m) (h0 : rightRoom y f ∈ S)
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l))
    {k : Pos} {w : ℕ} (h : holds known m k w = true) :
    Says W s S (ahead (corner y f k) (turn .L (facing f k))) (turn .L (facing f k)) w := by
  unfold holds at h
  simp only [cond_eq_ite] at h
  split_ifs at h with c1 c2
  · simp only [inner, Bool.and_eq_true] at c1
    have i1 := Nat.le_of_ble_eq_true c1.1.1; have i2 := Nat.le_of_ble_eq_true c1.1.2
    have j1 := Nat.le_of_ble_eq_true c1.2.1; have j2 := Nat.le_of_ble_eq_true c1.2.2
    have v3 := Nat.le_of_ble_eq_true c2
    refine ⟨fun _ => ?_, fun c => by omega, fun c => by omega⟩
    rw [loc_before]
    generalize w % 8 = v at *
    generalize w / 8 % 64 = j at *
    generalize w / 512 = i at *
    cases k <;> simp only at h <;>
      exact moved (P := fun i j => On W s (loc y f i j) v) (by simp only [before]; omega) (by simp only [before]; omega)
        (site_ok hm hl v3 (by omega) h)
  · simp only [inner, Bool.and_eq_true] at c1
    have i1 := Nat.le_of_ble_eq_true c1.1.1; have i2 := Nat.le_of_ble_eq_true c1.1.2
    have j1 := Nat.le_of_ble_eq_true c1.2.1; have j2 := Nat.le_of_ble_eq_true c1.2.2
    have v3 : 3 < w % 8 := by
      by_contra c; exact c2 (Nat.ble_eq_true_of_le (not_lt.mp c))
    have v8 : w % 8 < 8 := Nat.mod_lt _ (by norm_num)
    refine ⟨fun c => by omega, ?_⟩
    rw [slot_before]
    generalize w % 8 = v at *
    generalize w / 8 % 64 = j at *
    generalize w / 512 = i at *
    cases k <;> simp only at h <;>
      exact moved (P := fun i j => (v = 4 → slot y f i j ∈ S) ∧ (v = 5 → slot y f i j ∉ S))
        (by simp only [beforeRoom]; omega) (by simp only [beforeRoom]; omega)
        (room_ok h0 hl v3 v8 (by omega) h)

theorem allHold_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    {m : Corners} (hm : Knows W s y f m) (h0 : rightRoom y f ∈ S)
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l))
    {k : Pos} {l : List ℕ} (h : allHold known m k l = true) : ∀ w ∈ l,
      Says W s S (ahead (corner y f k) (turn .L (facing f k))) (turn .L (facing f k)) w := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [allHold, cond_eq_ite] at h
    split_ifs at h with c
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact holds_ok hm h0 hl c
    · exact ih h x hx

/-- What the list says of the room across the corner `k`. -/
theorem across_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    (hl : ∀ w ∈ known, Says W s S y f w ∨ (w % 8 ≤ 3 ∧
      ∃ l, loc y f ((w / 512 : ℕ) - 32) ((w / 8 % 64 : ℕ) - 32) = corner y f l)) (k : Pos) :
    (has known (across k + 4) = true → slot y f (acrossSlot k).1 (acrossSlot k).2 ∈ S) ∧
      (has known (across k + 5) = true → slot y f (acrossSlot k).1 (acrossSlot k).2 ∉ S) := by
  constructor <;> intro h
  · rcases hl _ (has_mem h) with c | ⟨c, -⟩
    · cases k <;> exact c.2.1 rfl
    · cases k <;> simp [across] at c
  · rcases hl _ (has_mem h) with c | ⟨c, -⟩
    · cases k <;> exact c.2.2 rfl
    · cases k <;> simp [across] at c

/-! ## One read -/

/-- What the test of a row says about an L that is possible. -/
theorem turnL_ok {look : ℕ → Option Row} {known : List ℕ} {k : Pos} {m m1 : Corners} {want new c : ℕ}
    {next n1 : List ℕ} (h : turnL look known k m want new c next = some n1)
    (hg : m.get k = 0 ∨ m.get k = want) (hc : close (m.set want k) = some m1) :
    (has known (across k + 4) = true ∨ 78 ≤ c + 18) ∧ (has known (across k + 5) = true ∨
      ∃ i r, look i = some r ∧ r.c ≤ c + 18 ∧ allHold known (m1.set new k) k r.known = true) := by
  have g : ((m.get k).beq 0 || (m.get k).beq want) = true := by
    rcases hg with e | e <;> simp [e]
  unfold turnL at h
  rw [g, hc] at h
  simp only [Bool.cond_true] at h
  simp only [cond_eq_ite, Bool.or_eq_true] at h
  split_ifs at h with a b
  · exact ⟨a.imp_right Nat.le_of_ble_eq_true, Or.inl b⟩
  · refine ⟨a.imp_right Nat.le_of_ble_eq_true, Or.inr ?_⟩
    cases next with
    | nil => simp at h
    | cons i rest =>
      simp only at h
      cases e : look i with
      | none => rw [e] at h; simp at h
      | some r =>
        rw [e] at h
        simp only [Bool.and_eq_true] at h
        split_ifs at h with b
        exact ⟨i, r, e, Nat.le_of_ble_eq_true b.1, b.2⟩

/-- What the test says at a corner. -/
theorem go_ok {look : ℕ → Option Row} {known : List ℕ} {fuel c : ℕ} {k : Pos} {m m1 : Corners}
    {next : List ℕ} (h : go look known fuel k m c next = true) (hc : close m = some m1) :
    (∃ x y, turnL look known k m1 1 2 c x = some y) ∧ (∃ x y, turnL look known k m1 2 3 c x = some y) ∧
      ∀ m2, m1.get k ≠ 2 → close (m1.set 1 k) = some m2 →
        13 ≤ c ∧ ∃ fuel' x, go look known fuel' k.next m2 (c - 13) x = true := by
  cases fuel with
  | zero => simp [go] at h
  | succ fuel =>
    unfold go at h
    rw [hc] at h
    simp only at h
    cases e1 : turnL look known k m1 1 2 c next with
    | none => rw [e1] at h; simp at h
    | some n1 =>
      rw [e1] at h
      simp only at h
      cases e2 : turnL look known k m1 2 3 c n1 with
      | none => rw [e2] at h; simp at h
      | some n2 =>
        rw [e2] at h
        refine ⟨⟨_, _, e1⟩, ⟨_, _, e2⟩, fun m2 g hc2 => ?_⟩
        have g' : (m1.get k).beq 2 = false := by
          rw [Bool.eq_false_iff]; exact fun c => g (Nat.eq_of_beq_eq_true c)
        simp only [g', Bool.cond_false, hc2] at h
        rw [cond_eq_ite] at h
        split_ifs at h with a
        exact ⟨Nat.le_of_ble_eq_true a, _, _, h⟩

/- An R brings the ant to the next corner, with 13 less to gain. -/
variable {look : ℕ → Option Row}

theorem At.right {W : Word n} (he : Even (lefts W n)) (hW : Separate W) {s : State n} {S : Set Site}
    {known : List ℕ} {y : Site} {f : Dir} {k : Pos} {m : Corners} {fuel c : ℕ} {next : List ℕ}
    (h : At W s S known y f k m) (hu : Uncharged W s (rightRoom s.site s.dir))
    (hg : go look known fuel k m c next = true) (a : W (s.phase s.site) = .R) :
    13 ≤ c ∧ ∃ fuel' m' x, At W (step W s) S known y f k.next m' ∧
      go look known fuel' k.next m' (c - 13) x = true := by
  have o := h.odd hu
  obtain ⟨m1, e1, k1⟩ := close_ok h.marks o
  have h1 : At W s S known y f k m1 := ⟨h.site, h.dir, h.home, k1, h.list⟩
  have shut : ajar W s s.site = false := by
    rw [Bool.eq_false_iff]; intro c; rw [(hW.at_ajar c).1] at a; exact absurd a (by simp)
  have mk := k1 k
  rw [← h.site] at mk
  have not2 : m1.get k ≠ 2 := by
    intro e; rw [e] at mk; simp [On, Mark, shut] at mk
  have k2 : Knows W s y f (m1.set 1 k) := by
    intro l; rw [get_set]; split_ifs with e
    · rw [e, ← h.site]; exact Or.inr (Or.inl ⟨rfl, shut⟩)
    · exact k1 l
  obtain ⟨m2, e2, k3⟩ := close_ok k2 o
  obtain ⟨c9, fuel', x, g⟩ := (go_ok hg e1).2.2 m2 not2 e2
  obtain ⟨n1, n2⟩ := corner_next y f k
  have shut' : ajar W (step W s) s.site = false := by rw [ajar_step W he]; simp [shut, a]
  refine ⟨c9, fuel', m2, x, ⟨?_, ?_, h.home, ?_, h1.list_step he⟩, g⟩
  · rw [step_site, a, h.site, h.dir, n1]
  · rw [step_dir, a, h.dir, n2]
  · -- the site just read is not ajar, and that is all that `m2` says of it
    intro l
    by_cases e : l = k
    · have at0 := k3 k
      rw [← h.site] at at0
      have free : m2.get k = 1 := by
        unfold close at e2
        simp only [cond_eq_ite] at e2
        split_ifs at e2 <;> simp only [Option.some.injEq] at e2 <;> subst e2 <;>
          cases k <;> simp_all [Corners.set, Corners.get]
      rw [e, free, ← h.site]; exact Or.inr (Or.inl ⟨rfl, shut'⟩)
    · exact on_step he (by rw [h.site]; exact fun c => e (corner_inj c)) (k3 l)

/-- An L takes the ant across the corner. If it leaves `S` there, enough was left to gain. If not, a row of
the table is true in the new state. -/
theorem At.left {W : Word n} (he : Even (lefts W n)) (hW : Separate W) {s : State n} {S : Set Site}
    {known : List ℕ} {y : Site} {f : Dir} {k : Pos} {m : Corners} {fuel c : ℕ} {next : List ℕ}
    (h : At W s S known y f k m) (hu : Uncharged W s (rightRoom s.site s.dir))
    (hg : go look known fuel k m c next = true) (a : W (s.phase s.site) = .L) :
    (rightRoom (step W s).site (step W s).dir ∉ S → 78 ≤ c + 18) ∧
      (rightRoom (step W s).site (step W s).dir ∈ S → ∃ i r, look i = some r ∧ r.c ≤ c + 18 ∧
        ∀ w ∈ r.known, Says W (step W s) S (step W s).site (step W s).dir w) := by
  have o := h.odd hu
  obtain ⟨m1, e1, k1⟩ := close_ok h.marks o
  have mk := k1 k
  rw [← h.site] at mk
  have hs : (step W s).site = ahead (corner y f k) (turn .L (facing f k)) := by
    rw [step_site, a, h.site, h.dir]
  have hd : (step W s).dir = turn .L (facing f k) := by rw [step_dir, a, h.dir]
  -- the kind of L, and the mark of the site before and after
  obtain ⟨want, new, hx, hwant, before', after'⟩ : ∃ want new, (∃ x y, turnL look known k m1 want new c x = some y) ∧
      (m1.get k = 0 ∨ m1.get k = want) ∧ On W s s.site want ∧ On W (step W s) s.site new := by
    obtain ⟨g1, g2, -⟩ := go_ok hg e1
    cases v : ajar W s s.site with
    | false =>
      refine ⟨1, 2, g1, ?_, Or.inr (Or.inl ⟨rfl, v⟩), Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
      · rcases mk with e | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, e⟩
        · exact Or.inl e
        · exact Or.inr e
        · rw [v] at e; exact absurd e (by simp)
        · rw [a] at e; exact absurd e (by simp)
      · rw [ajar_step W he]; simp [v, a]
    | true =>
      refine ⟨2, 3, g2, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, v⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))⟩
      · rcases mk with e | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
        · exact Or.inl e
        · rw [v] at e; exact absurd e (by simp)
        · exact Or.inr e
        · rw [v] at e; exact absurd e (by simp)
      · rw [ajar_step W he]; simp [v, a]
      · rw [step_phase, ite_eq_left rfl]; exact (hW.at_ajar v).2
  obtain ⟨x, x', hx⟩ := hx
  have k2 : Knows W s y f (m1.set want k) := by
    intro l; rw [get_set]; split_ifs with e
    · rw [e, ← h.site]; exact before'
    · exact k1 l
  obtain ⟨m2, e2, k3⟩ := close_ok k2 o
  obtain ⟨t1, t2⟩ := turnL_ok hx hwant e2
  have list' := h.list_step he
  obtain ⟨r1, r2⟩ := across_ok list' k
  have rm : rightRoom (step W s).site (step W s).dir = slot y f (acrossSlot k).1 (acrossSlot k).2 := by
    rw [hs, hd, slot_across]
  rw [rm]
  refine ⟨fun no => t1.resolve_left fun c => no (r1 c), fun yes => ?_⟩
  obtain ⟨i, r, e, cr, al⟩ := t2.resolve_left fun c => r2 c yes
  refine ⟨i, r, e, cr, ?_⟩
  rw [hs, hd]
  exact allHold_ok (h.marks_step he k3 after') h.home list' al

/-! ## At the start of a stay -/

theorem first_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ} {y : Site} {f : Dir}
    (h : ∀ w ∈ known, Says W s S y f w) (x : ℕ) :
    On W s (loc y f ((x / 64 : ℕ) - 32) ((x % 64 : ℕ) - 32)) (first known x) := by
  have key : ∀ v ≤ 3, has known (x * 8 + v) = true →
      On W s (loc y f ((x / 64 : ℕ) - 32) ((x % 64 : ℕ) - 32)) v := by
    intro v hv c
    have := (h _ (has_mem c)).1 (by omega)
    rwa [show (x * 8 + v) % 8 = v by omega, show (x * 8 + v) / 8 % 64 = x % 64 by omega,
      show (x * 8 + v) / 512 = x / 64 by omega] at this
  unfold first
  simp only [cond_eq_ite]
  split_ifs with a b c
  · exact key 1 (by norm_num) a
  · exact key 2 (by norm_num) b
  · exact key 3 (by norm_num) c
  · exact Or.inl rfl

/-- A sound lookup table. -/
def Sound (look : ℕ → Option Row) : Prop :=
  ∀ {i : ℕ} {r : Row}, look i = some r → good look r = true

def X (S : Set Site) (y : Site) (d : Dir) (i j : ℤ) := slot y d i j ∉ S

def Shape (S : Set Site) (y : Site) (d : Dir) :=
  let x := X S y d
  (opp y (rightRoom y d) ∉ S ∧ x (-1) (-1) ∧ x (-1) 1 ∧ x (-2) 0 ∧ x (-2) 2) ∨
    (x (-1) 1 ∧ x 1 1 ∧ x 0 2 ∧ x 2 2)

theorem shape {W : Word n} (s : State n) (t : ℕ) (f : Site → ℤ)
    (axis : f = Prod.fst ∨ f = Prod.snd) (j : ℕ) (hj : 1 ≤ j)
    (a : W ((run W s t).phase (run W s t).site) = .L)
    (out : roomAt W s t ∉ outer f (roomAt W s 0) j)
    (yes : roomAt W s (t+1) ∈ outer f (roomAt W s 0) j) :
    Shape (outer f (roomAt W s 0) j) (run W s (t+1)).site (run W s (t+1)).dir := by
  have o : ¬ j+1 ≤ (f (roomAt W s t) - f (roomAt W s 0)).natAbs :=
    fun b => out ⟨b, col_roomAt W s t⟩
  have y : j+1 ≤ (f (roomAt W s (t+1)) - f (roomAt W s 0)).natAbs := yes.1
  generalize roomAt W s 0 = h at o y ⊢
  unfold roomAt at o y
  rw [run, step_site, step_dir, a] at y ⊢
  generalize (run W s t).site = z at o y ⊢
  generalize (run W s t).dir = d at o y ⊢
  have no (v : Site) (hv : (f v - f h).natAbs ≤ j) : v ∉ outer f h j :=
    fun u => (Nat.not_succ_le_self j) (le_trans u.1 hv)
  unfold Shape X
  rcases axis with rfl|rfl <;> cases d <;>
    simp only [slot, loc, along, ahead, turn, rightRoom, opp] at * <;>
    first | (left; refine ⟨no _ ?_, no _ ?_, no _ ?_, no _ ?_, no _ ?_⟩ <;> omega)
          | (right; refine ⟨no _ ?_, no _ ?_, no _ ?_, no _ ?_⟩ <;> omega)

def Entry (look : ℕ → Option Row) : Prop :=
  (∃ i r, look i = some r ∧ r.c ≤ 135 ∧ r.known = [16125,16141,15621,15637]) ∧
  (∃ i r, look i = some r ∧ r.c ≤ 122 ∧ r.known = [16650,16141,17165,16661,17685]) ∧
  (∃ i r, look i = some r ∧ r.c ≤ 122 ∧ r.known = [16649,16141,17165,16661,17685])

theorem opening {W : Word n} (he : Even (lefts W n)) (s : State n) (S : Set Site)
    (a : W (s.phase s.site) = .L) (start : Entry look)
    (sh : Shape S (step W s).site (step W s).dir) :
    ∃ i r, look i = some r ∧
      (r.c ≤ 122 ∨ (opp (step W s).site (rightRoom (step W s).site (step W s).dir) ∉ S ∧ r.c ≤ 135)) ∧
      ∀ w ∈ r.known, Says W (step W s) S (step W s).site (step W s).dir w := by
  let y := (step W s).site
  let d := (step W s).dir
  have site : loc y d 0 1 = s.site := by
    unfold y d
    rw [step_site, step_dir, a]
    exact enter_site s
  have room {w : ℕ} (hw : w % 8 = 5) {i j : ℤ}
      (hi : ((w / 512 : ℕ) : ℤ) - 32 = i) (hj : ((w / 8 % 64 : ℕ) : ℤ) - 32 = j)
      (h : X S y d i j) : Says W (step W s) S y d w := by
    refine ⟨fun e => by omega, fun e => by omega, fun _ => ?_⟩
    rw [hi,hj]
    exact h
  rcases sh with ⟨off,p,q,r,u⟩ | ⟨p,q,r,u⟩
  · obtain ⟨i,b,e,c,h⟩ := start.1
    refine ⟨i,b,e,Or.inr ⟨off,c⟩,?_⟩
    rw [h]
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact room rfl (by decide) (by decide) p
    · exact room rfl (by decide) (by decide) q
    · exact room rfl (by decide) (by decide) r
    · exact room rfl (by decide) (by decide) u
  · have aux : ∀ w ∈ [16141,17165,16661,17685], Says W (step W s) S y d w := by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact room rfl (by decide) (by decide) p
      · exact room rfl (by decide) (by decide) q
      · exact room rfl (by decide) (by decide) r
      · exact room rfl (by decide) (by decide) u
    cases v : ajar W s s.site with
    | false =>
      obtain ⟨i,b,e,c,h⟩ := start.2.1
      refine ⟨i,b,e,Or.inl c,?_⟩
      rw [h]
      intro w hw
      rcases List.mem_cons.mp hw with rfl|k
      · refine ⟨fun _ => ?_, fun k => by contradiction, fun k => by contradiction⟩
        change On W (step W s) (loc y d 0 1) 2
        rw [site]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [ajar_step W he]; simp [v,a]⟩))
      · exact aux w k
    | true =>
      obtain ⟨i,b,e,c,h⟩ := start.2.2
      refine ⟨i,b,e,Or.inl c,?_⟩
      rw [h]
      intro w hw
      rcases List.mem_cons.mp hw with rfl|k
      · refine ⟨fun _ => ?_, fun k => by contradiction, fun k => by contradiction⟩
        change On W (step W s) (loc y d 0 1) 1
        rw [site]
        exact Or.inr (Or.inl ⟨rfl, by rw [ajar_step W he]; simp [v,a]⟩)
      · exact aux w k


theorem At.start (look_good : Sound look) {W : Word n} {s : State n} {S : Set Site} {i : ℕ} {r : Row} (hr : look i = some r)
    (h : ∀ w ∈ r.known, Says W s S s.site s.dir w) (h0 : rightRoom s.site s.dir ∈ S) :
    At W s S r.known s.site s.dir .a (corners r.known) ∧
      go look r.known 4 .a (corners r.known) r.c r.next = true := by
  refine ⟨⟨by simp [corner, loc], rfl, h0, ?_, fun w hw => Or.inl (h w hw)⟩, look_good hr⟩
  intro k
  cases k
  · exact first_ok h 2080
  · exact first_ok h 2144
  · exact first_ok h 2145
  · exact first_ok h 2081

def Reserve (look : ℕ → Option Row) : Prop :=
  ∀ {i : ℕ} {r : Row}, look i = some r → 56 ≤ r.c

open RoomBound
open Classical in
theorem internal (low : Reserve look) (valid : Sound look) (start : Entry look)
    (W : Word n) (he : Even (lefts W n)) (hW : Separate W) (s : State n) (T : ℕ) (endL : AfterL W s T)
    (S : Set Site)
    (boundary : ∀ t, W ((run W s t).phase (run W s t).site) = .L →
      roomAt W s t ∉ S → roomAt W s (t+1) ∈ S →
      Shape S (run W s (t+1)).site (run W s (t+1)).dir)
    (out : rightRoom s.site s.dir ∉ S) (hS : ∀ r ∈ S, Uncharged W s r) :
    (both W s T S : ℝ) ≤ paid (31 / 13) W s T S + 35/13 := by
  have time_succ : ∀ t, both W s (t + 1) S = both W s t S +
      if roomAt W s t ∈ S ∧ opp (run W s t).site (roomAt W s t) ∈ S then 1 else 0 := by
    intro t; unfold both; convert card_filter_succ _ t
  have paid_succ : ∀ t, paid (31 / 13) W s (t + 1) S = paid (31 / 13) W s t S +
      if roomAt W s t ∈ S ∨ roomAt W s (t + 1) ∈ S then
        cost (31 / 13) W ((run W s t).phase (run W s t).site) else 0 := by
    intro t; unfold paid; rw [sum_range_succ]
  have main : ∀ t, (roomAt W s t ∈ S → ∃ known y f k m fuel, ∃ c : ℕ, ∃ next,
        At W (run W s t) S known y f k m ∧ go look known fuel k m c next = true ∧
        (AfterL W s t → 56 ≤ c) ∧
        (13 * (both W s t S : ℝ) - 13 * paid (31 / 13) W s t S + c ≤ 91 ∨
        (opp (run W s t).site (roomAt W s t) ∉ S ∧
         13 * (both W s t S : ℝ) - 13 * paid (31 / 13) W s t S ≤ 0 ∧
         13 * (both W s t S : ℝ) - 13 * paid (31 / 13) W s t S + c ≤ 104))) ∧
      (roomAt W s t ∉ S → 13 * (both W s t S : ℝ) - 13 * paid (31 / 13) W s t S ≤ 0) := by
    intro t
    induction t with
    | zero =>
      have r0 : roomAt W s 0 = rightRoom s.site s.dir := rfl
      rw [r0]
      simp [out, both, paid]
    | succ t ih =>
      have cs := cost_here (31 / 13) W (run W s t)
      have rs : roomAt W s (t + 1) = rightRoom (step W (run W s t)).site (step W (run W s t)).dir := rfl
      have ru : run W s (t + 1) = step W (run W s t) := rfl
      have stay := room_step W (run W s t)
      rw [time_succ, paid_succ, cs]
      by_cases inS : roomAt W s t ∈ S
      · obtain ⟨known, y, f, k, m, fuel, c, next, h, hg, -, le⟩ := ih.1 inS
        have hu := uncharged_run W he s _ (hS _ inS) t
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · obtain ⟨l1, l2⟩ := h.left he hW hu hg a
          simp only [inS, a, ite_true, true_or, true_and]
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · have hnext : opp (run W s t).site (roomAt W s t) ∈ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at yes
            rw [ite_eq_left hnext]
            have le := le.resolve_right (fun k => k.1 hnext)
            obtain ⟨i, r, e, cr, tr⟩ := l2 (rs ▸ yes)
            obtain ⟨g1, g2⟩ := At.start valid e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => low e, ?_⟩
            have : (r.c : ℝ) ≤ c + 18 := by exact_mod_cast cr
            left; push_cast; linarith
          · have hnext : opp (run W s t).site (roomAt W s t) ∉ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at no
            rw [ite_eq_right hnext]
            have : (78 : ℝ) ≤ c + 18 := by exact_mod_cast l1 (rs ▸ no)
            push_cast; rcases le with le|⟨_,le,_⟩ <;> linarith
        · have a' := not_L.mp a
          have shut : ajar W (run W s t) (run W s t).site = false := by
            rw [Bool.eq_false_iff]; exact fun c => a (hW.at_ajar c).1
          obtain ⟨c9, fuel', m', x, g1, g2⟩ := h.right he hW hu hg a'
          have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS, a, shut, ite_true, ite_false, or_self, true_and]
          refine ⟨fun _ => ⟨_, _, _, _, _, _, c - 13, _, ru ▸ g1, g2, ?_, ?_⟩, fun no => absurd trivial no⟩
          · rintro ⟨v,eq,l⟩
            have : v = t := by omega
            subst v
            exact absurd l a
          left
          rw [Nat.cast_sub c9]
          split
          · rename_i hnext
            have := le.resolve_right (fun k => k.1 hnext)
            push_cast; linarith
          · push_cast; rcases le with le|⟨_,_,le⟩ <;> linarith
      · have le := ih.2 inS
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · simp only [inS, a, ite_true, ite_false, false_or, false_and]
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · rw [ite_eq_left yes]
            obtain ⟨i, r, e, c, tr⟩ := opening he (run W s t) S a start (boundary t a inS yes)
            obtain ⟨g1, g2⟩ := At.start valid e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => low e, ?_⟩
            push_cast
            rcases c with c|⟨off,c⟩
            · have : (r.c : ℝ) ≤ 122 := by exact_mod_cast c
              left; linarith
            · have : (r.c : ℝ) ≤ 135 := by exact_mod_cast c
              exact Or.inr ⟨off, by linarith, by linarith⟩
          · rw [ite_eq_right no]; push_cast; linarith
        · have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS, a, ite_false, or_self, false_and]
          refine ⟨fun h => h.elim, fun _ => ?_⟩
          push_cast; linarith
  have last : 13 * (both W s T S : ℝ) - 13 * paid (31 / 13) W s T S ≤ 35 := by
    by_cases h : roomAt W s T ∈ S
    · obtain ⟨_, _, _, _, _, _, c, _, _, _, reserve, le⟩ := (main T).1 h
      have : (56 : ℝ) ≤ c := by exact_mod_cast reserve endL
      rcases le with le|⟨_,le,_⟩ <;> linarith
    · have := (main T).2 h
      linarith
  linarith

theorem ticket (low : Reserve look) (valid : Sound look) (start : Entry look) : RoomBound.Ticket :=
  fun s t endL f axis j hj o h => internal low valid start RRRLL RRRLL_rule.2.1 RRRLL_rule.2.2.1 s t endL _
    (fun u => shape s u f axis j hj) o h

end WordAnt.Sharp
