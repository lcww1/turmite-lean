import TurmiteLean.Highways.WordWalker

/-!
# One penultimate R — physical moves and square circuits

Write m = n - 2. A mark is true for a right turn. No deletion of squares
is performed on the tape. Each square contributes four physical moves.
-/

namespace TurmiteLean.Highways.SingleRight

def word (m : Nat) : Word :=
  ⟨List.replicate m .left ++ [.right, .left], by simp⟩

@[simp] theorem word_length (m : Nat) : (word m).turns.length = m + 2 := by
  simp [word]

def mark (m : Nat) (s : State) : Bool := decide (s.read = m)

theorem turn_rule (m i : Nat) :
    (word m).turns[i]?.getD .left = if i = m then .right else .left := by
  unfold word
  dsimp
  by_cases h : i < m
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h, Nat.ne_of_lt h]
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt h), List.length_replicate]
  cases e : i - m with
  | zero => simp [show i = m by omega]
  | succ j => cases j <;> simp [show i ≠ m by omega]

def run (m : Nat) (s : State) : Nat → State
  | 0 => s
  | t+1 => step (word m) (run m s t)

theorem run_add (m : Nat) (s : State) (u v : Nat) :
    run m s (u+v) = run m (run m s u) v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [← Nat.add_assoc, run, ih, run]

def trace (m : Nat) (s : State) : Nat → List Bool
  | 0 => []
  | t+1 => trace m s t ++ [mark m (run m s t)]

theorem trace_add (m : Nat) (s : State) (u v : Nat) :
    trace m s (u+v) = trace m s u ++ trace m (run m s u) v := by
  induction v with
  | zero => simp [trace]
  | succ v ih => rw [← Nat.add_assoc, trace, ih, run_add, trace, List.append_assoc]

/-- All possible departures of a block, including corners of zero-lap squares. -/
def patch : List Cell :=
  [(0,0),(1,0),(2,0),(3,0),(4,0),
   (0,1),(1,1),(2,1),(3,1),(4,1),(5,1),
   (0,2),(1,2),(2,2),(3,2),(4,2),(5,2),
   (0,3),(1,3),(2,3),(3,3),(4,3),(5,3),
   (-1,4),(0,4),(1,4),(2,4),(3,4),(4,4),(5,4),
   (-1,5),(0,5),(1,5),(2,5),(3,5),(4,5),
   (0,6),(1,6)]

structure Trip (m : Nat) (s t : State) (w : List Bool) (area : List Cell := patch) : Prop where
  finish : run m s w.length = t
  turns : trace m s w.length = w
  inside : ∀ i, i < w.length → (run m s i).cell ∈ area

variable {area : List Cell} {m : Nat} {s t u : State} {v w : List Bool}

theorem Trip.join (l : Trip m s t v area) (r : Trip m t u w area) : Trip m s u (v ++ w) area where
  finish := by rw [List.length_append, run_add, l.finish, r.finish]
  turns := by rw [List.length_append, trace_add, l.turns, l.finish, r.turns]
  inside i hi := by
    rw [List.length_append] at hi
    by_cases h : i < v.length
    · exact l.inside i h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [run_add, l.finish]
    exact r.inside j (by omega)

abbrev Tape := Cell → Nat

def put (f : Tape) (p : Cell) (x : Nat) : Tape := fun z => if z = p then x else f z

theorem single {p : Cell} {d : Side} {f : Tape} {x y : Nat} {r : Bool}
    (mem : p ∈ area) (read : f p = x)
    (tr : decide (x = m) = r) (wr : (x+1) % (m+2) = y) :
    let e := if r then Parity.turnRight d else Parity.turnLeft d
    Trip m ⟨p,d,f⟩ ⟨neighbour p e,e,put f p y⟩ [r] area := by
  constructor
  · change step (word m) ⟨p,d,f⟩ = _
    simp only [step, State.read, read, word_length, wr, turn_rule]
    subst r
    by_cases h : x = m <;> simp [h, Parity.turn] <;> rfl
  · change [decide (f p = m)] = [r]
    rw [read, tr]
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact mem

/-- k successive departures at one corner of an all-left square.
The last colour m+1 is left too and wraps immediately to 0. -/
def Bump (m k x y : Nat) : Prop :=
  (k = 0 ∧ y = x) ∨ (x+k ≤ m ∧ y = x+k) ∨
  (x = m+1 ∧ 0 < k ∧ k ≤ m+1 ∧ y+1 = k)

theorem Bump.zero {x y : Nat} (h : Bump m 0 x y) : y = x := by
  unfold Bump at h
  omega

theorem Bump.next {x y k : Nat} (h : Bump m (k+1) x y) :
    ∃ z, x ≠ m ∧ (x+1) % (m+2) = z ∧ Bump m k z y := by
  unfold Bump at *
  rcases h with h | h | h
  · omega
  · exact ⟨x+1, by omega, Nat.mod_eq_of_lt (by omega), by omega⟩
  · exact ⟨0, by omega, by rw [show x+1 = m+2 by omega, Nat.mod_self], by omega⟩

/-- Iterate a unit square from any corner and heading. -/
theorem laps {p q r z : Cell} {d e g h : Side} {f : Tape} {k a b c i : Nat}
    (de : Parity.turnLeft d = e) (eg : Parity.turnLeft e = g)
    (gh : Parity.turnLeft g = h) (hd : Parity.turnLeft h = d)
    (pq : neighbour p e = q) (qr : neighbour q g = r)
    (rz : neighbour r h = z) (zp : neighbour z d = p)
    (mp : p ∈ area) (mq : q ∈ area) (mr : r ∈ area) (mz : z ∈ area)
    (distinct : p ≠ q ∧ p ≠ r ∧ p ≠ z ∧ q ≠ r ∧ q ≠ z ∧ r ≠ z)
    (pa : Bump m k (f p) a) (qb : Bump m k (f q) b)
    (rc : Bump m k (f r) c) (zi : Bump m k (f z) i) :
    Trip m ⟨p,d,f⟩ ⟨p,d,put (put (put (put f p a) q b) r c) z i⟩
      (List.replicate (4*k) false) area := by
  obtain ⟨hpq,hpr,hpz,hqr,hqz,hrz⟩ := distinct
  induction k generalizing f with
  | zero =>
    have eq : put (put (put (put f p a) q b) r c) z i = f := by
      rw [pa.zero, qb.zero, rc.zero, zi.zero]
      funext l
      simp only [put]
      repeat' split <;> try simp_all only
    rw [eq]
    exact ⟨rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a',na,wa,pa'⟩ := pa.next
    obtain ⟨b',nb,wb,qb'⟩ := qb.next
    obtain ⟨c',nc,wc,rc'⟩ := rc.next
    obtain ⟨i',ni,wi,zi'⟩ := zi.next
    have t₁ := single (d := d) mp (f := f) rfl (decide_eq_false na) wa
    have t₂ := single (d := e) mq (f := put f p a')
      (by simp [put, Ne.symm hpq] : put f p a' q = f q) (decide_eq_false nb) wb
    have t₃ := single (d := g) mr (f := put (put f p a') q b')
      (by simp [put, Ne.symm hqr, Ne.symm hpr] : put (put f p a') q b' r = f r)
      (decide_eq_false nc) wc
    have t₄ := single (d := h) mz (f := put (put (put f p a') q b') r c')
      (by simp [put, Ne.symm hpz, Ne.symm hqz, Ne.symm hrz] :
        put (put (put f p a') q b') r c' z = f z) (decide_eq_false ni) wi
    simp only [Bool.false_eq_true, ↓reduceIte, de, eg, gh, hd, pq, qr, rz, zp] at t₁ t₂ t₃ t₄
    let f' := put (put (put (put f p a') q b') r c') z i'
    have next := ih (f := f')
      (by simpa [f',put,hpq,hpr,hpz] using pa')
      (by simpa [f',put,hqr,hqz] using qb')
      (by simpa [f',put,hrz] using rc')
      (by simpa [f',put] using zi')
    have eq : put (put (put (put f' p a) q b) r c) z i =
        put (put (put (put f p a) q b) r c) z i := by
      funext l
      simp only [f',put]
      repeat' first | rfl | split
    rw [eq] at next
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ,
      List.replicate_succ]
    exact t₁.join (t₂.join (t₃.join (t₄.join next)))

/-- Write exact lattice coordinates into a composite certificate at each join. -/
theorem Trip.right {p : Cell} {d : Side} {f : Tape} (h : Trip m s ⟨p,d,f⟩ w area)
    (q : Cell) (e : Side) (mem : p ∈ area) (he : Parity.turnRight d = e)
    (hq : neighbour p e = q) (read : f p = m) :
    Trip m s ⟨q,e,put f p (m+1)⟩ (w ++ [true]) area := by
  subst e q
  exact h.join (single (m := m) (r := true) mem read (by simp) (Nat.mod_eq_of_lt (by omega)))

theorem Trip.left {p : Cell} {d : Side} {f : Tape} (h : Trip m s ⟨p,d,f⟩ w area)
    (q : Cell) (e : Side) (x y : Nat) (mem : p ∈ area) (he : Parity.turnLeft d = e)
    (hq : neighbour p e = q) (read : f p = x) (ok : Bump m 1 x y) :
    Trip m s ⟨q,e,put f p y⟩ (w ++ [false]) area := by
  subst e q
  obtain ⟨z,ne,wr,hz⟩ := ok.next
  rw [hz.zero]
  exact h.join (single mem read (decide_eq_false ne) wr)

theorem Trip.square {p : Cell} {d : Side} {f : Tape} (trip : Trip m s ⟨p,d,f⟩ w area)
    (k : Nat) (q r z : Cell) (e g h : Side)
    (x₁ x₂ x₃ x₄ a b c i : Nat)
    (de : Parity.turnLeft d = e) (eg : Parity.turnLeft e = g)
    (gh : Parity.turnLeft g = h) (hd : Parity.turnLeft h = d)
    (pq : neighbour p e = q) (qr : neighbour q g = r)
    (rz : neighbour r h = z) (zp : neighbour z d = p)
    (mp : p ∈ area) (mq : q ∈ area) (mr : r ∈ area) (mz : z ∈ area)
    (distinct : p ≠ q ∧ p ≠ r ∧ p ≠ z ∧ q ≠ r ∧ q ≠ z ∧ r ≠ z)
    (reads : f p = x₁ ∧ f q = x₂ ∧ f r = x₃ ∧ f z = x₄)
    (ok : Bump m k x₁ a ∧ Bump m k x₂ b ∧ Bump m k x₃ c ∧ Bump m k x₄ i) :
    Trip m s ⟨p,d,put (put (put (put f p a) q b) r c) z i⟩
      (w ++ List.replicate (4*k) false) area := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := reads
  exact trip.join (laps de eg gh hd pq qr rz zp mp mq mr mz distinct
    ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)

end TurmiteLean.Highways.SingleRight
