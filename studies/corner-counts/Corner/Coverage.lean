import Corner.History
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000


def full (w : Word) (mask : Nat) : Bool :=
  let idx := List.range (2*w.turns.length)
  idx.all fun i => idx.all fun j => allFlags.all fun f =>
    if legal (letter w (i/2)) (letter w (j/2)) i j f
    then mask.testBit (stamp i j f.x f.y) else true

theorem recover {n i x : Nat} (hi : i < n) (hx : x < n) :
    ((i+x)%n+n-i)%n = x := by
  rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod,
      show i+x+(n-i)=x+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem sizeX (f : Flags) : f.x ≤ 2 := by
  unfold Flags.x; cases f.extra <;> decide
theorem sizeY (f : Flags) : f.y ≤ 2 := by
  unfold Flags.y; cases f.east <;> cases f.west <;> decide

theorem exactLabel {w : Word} (big : 2 < 2*w.turns.length) (l : Nat) :
    let f := flags (letters w (field w l))
    label w l = stamp (field w l a) (field w l b) f.x f.y := by
  have h := (Admissible.board (good w) l).valid
  have h1 : field w l a < 2*w.turns.length := h a
  have h2 : field w l b < 2*w.turns.length := h b
  let f := flags (letters w (field w l))
  have e : field w (l+1) a = (field w l a + f.x) % (2*w.turns.length) := by
    rw [← countA]; rfl
  have g : field w (l+1) b = (field w l b + f.y) % (2*w.turns.length) := by
    rw [← countB]; rfl
  dsimp only [label, stampOf]
  rw [e,g,recover h1 (Nat.lt_of_le_of_lt (sizeX f) big),
    recover h2 (Nat.lt_of_le_of_lt (sizeY f) big)]

theorem sameFlags {u v : Rotor} {i j : Nat} {f g : Flags}
    (hf : legal u v i j f) (hg : legal u v i j g)
    (x : f.x = g.x) (y : f.y = g.y) : f = g := by
  have E : f.extra = g.extra := by
    unfold Flags.x at x
    cases h : f.extra <;> cases e : g.extra <;> simp_all
  have B : f.east = g.east := by
    cases u with
    | left => rw [hf.2.1 rfl,hg.2.1 rfl,E]
    | right => rw [hf.1 rfl,hg.1 rfl]
  have D : f.west = g.west := by
    unfold Flags.y at y; rw [B] at y
    cases h : f.west <;> cases e : g.west <;> simp_all
  cases f; cases g; simp_all

theorem realize {w : Word} {P : Tape} {t : Nat} (size : 2*w.turns.length ≤ 8)
    (big : 2 < 2*w.turns.length) (S : Sound w P t) (H : full w P.mask = true)
    {i j : Nat} {f : Flags}
    (hi : i < 2*w.turns.length) (hj : j < 2*w.turns.length)
    (hf : legal (letter w (i/2)) (letter w (j/2)) i j f) :
    ∃ l, T w (l+1) ≤ t ∧ field w l a = i ∧ field w l b = j ∧
      flags (letters w (field w l)) = f := by
  simp only [full,List.all_eq_true,List.mem_range] at H
  have hb := H i hi j hj f (memFlags f)
  rw [ite_eq_left hf] at hb
  obtain ⟨l,lt,h⟩ := S.2.2 _ hb
  rw [exactLabel big] at h
  let g := flags (letters w (field w l))
  have B : Admissible w (field w l) := (good w).board l
  have e : field w l a = i ∧ field w l b = j ∧ g.x = f.x ∧ g.y = f.y := by
    change stamp _ _ g.x g.y = _ at h
    unfold stamp at h
    have := B.valid b
    have X := sizeX f; have Y := sizeY f; have U := sizeX g; have V := sizeY g
    omega
  obtain ⟨rfl,rfl,hx,hy⟩ := e
  have mir : ∀ x, field w l (mirror x) = field w l x := board_mirror (good w) (fun _ => rfl) l
  have sym : ∀ x, letters w (field w l) (mirror x) = letters w (field w l) x := by
    intro x; simp only [letters,mir]
  exact ⟨l,lt,rfl,rfl,sameFlags (allowed B sym) hf hx hy⟩

theorem hit {r : Cell → Rotor} {L : Nat} (C : Closed r L)
    (sym : ∀ x, r (mirror x) = r x) {h : Side}
    (en : enabled (flags r) (r b) h = true) : OnContour r (target h) := by
  cases h with
  | north => exact onHome
  | east => exact (marking ea).mp en
  | west => exact on_mirror C sym ((marking ea).mp en)
  | south =>
    change (flags r).south (r b) = true at en
    cases hb : r b with
    | left =>
      rw [hb] at en
      rw [show target .south = next r wb from (southFromW hb).symm,C.on_next]
      exact (marking wb).mp en
    | right =>
      rw [hb] at en
      rw [show target .south = next r ea from (southFromE hb).symm,C.on_next]
      exact (marking ea).mp en

theorem lower {w : Word} {P : Tape} {t : Nat} (size : 2*w.turns.length ≤ 8)
    (big : 2 < 2*w.turns.length) (S : Sound w P t) (H : full w P.mask = true)
    {k : Nat} (hk : 0 < k) {z : Row} (mem : z ∈ catalogue w k) :
    ∃ u, u < k*t ∧ Records (orbit (dilate w (2*k) (by omega)) u) z := by
  unfold catalogue at mem
  obtain ⟨i,hi,m1⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,m2⟩ := List.mem_flatMap.mp m1
  obtain ⟨f,hf,m3⟩ := List.mem_flatMap.mp m2
  obtain ⟨m,hm,m4⟩ := List.mem_flatMap.mp m3
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp m4
  have lm := List.mem_range.mp hm
  obtain ⟨l,lt,rfl,rfl,rfl⟩ := realize size big S H (List.mem_range.mp hi)
    (List.mem_range.mp hj) (of_decide_eq_true (List.mem_filter.mp hf).2)
  let σ := field w l
  have B : Admissible w σ := (good w).board l
  have mir : ∀ x, σ (mirror x) = σ x := board_mirror (good w) (fun _ => rfl) l
  have sym : ∀ x, letters w σ (mirror x) = letters w σ x := by
    intro x; simp only [letters,mir]
  have en : enabled (flags (letters w σ)) (letters w σ b) h = true := (List.mem_filter.mp hh).2
  obtain ⟨q,hq,eq⟩ := B.closed.index (hit B.closed sym en)
  have vq : q < lapLength w blank0 l := hq
  have fEq := (rowFormula B.closed sym mir k w.turns.length m q hq h eq).2
  let u := k * T w l + m * lapLength w blank0 l + q
  have ut : u < k*t := Nat.lt_of_lt_of_le (round_lt k lm vq) (Nat.mul_le_mul_left k lt)
  refine ⟨u,ut,?_⟩
  rw [← ant_blank w k hk]
  have e : ant w blank0 k hk u = _ := ant_state (good w) k hk l m q lm (by omega)
  change Records (ant w blank0 k hk u) _
  rw [e]
  erw [← fEq]
  exact ⟨eq,rfl⟩

def Appears (v : Word) (z : Row) := ∃ t, Records (orbit v t) z

def Exhaustive (w : Word) (t : Nat) : Prop :=
  ∀ k (hk : 0 < k) (z : Row),
    (Appears (dilate w (2*k) (by omega)) z ↔ z ∈ catalogue w k) ∧
    (z ∈ catalogue w k → ∃ u, u < k*t ∧ Records (orbit (dilate w (2*k) (by omega)) u) z)

/-- One verified base prefix suffices for all multipliers. Only the
three-bit implementation of the coverage test needs the size restriction. -/
theorem certify {w : Word} {P : Tape} {t : Nat} (size : 2*w.turns.length ≤ 8)
    (big : 2 < 2*w.turns.length) (runEq : march w zero t = P) (ok : P.ok = true)
    (H : full w P.mask = true) : Exhaustive w t := by
  subst P
  have sm : (doubled w).turns.length ≤ 8 := by rw [doubled,length_dilate]; exact size
  have S := replaySound w sm t ok
  intro k hk z
  have lo := lower size big S H hk (z:=z)
  refine ⟨⟨?_,?_⟩,lo⟩
  · rintro ⟨u,h⟩; exact upper w k hk u z h
  · intro h; obtain ⟨u,_,p⟩ := lo h; exact ⟨u,p⟩

end TurmiteLean.EvenDilation.Corner

