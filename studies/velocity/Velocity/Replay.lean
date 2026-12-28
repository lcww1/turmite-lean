import TurmiteLean.Highways.Memory.Repeat

/-! Translation certificates for the existing literal word walker.
Following Tim McNamara, Linear escape forces a highway, §1. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory

def coord (e : Side) (z : Cell) : Int :=
  match e with
  | .east => z.1
  | .west => -z.1
  | .north => z.2
  | .south => -z.2

theorem coord_shift (e : Side) (v z : Cell) :
    coord e (shift v z) = coord e z + coord e v := by
  cases e <;> simp only [coord, shift] <;> omega

theorem unit (w : Word) (s : State) (e : Side) (t : Nat) :
    coord e (pos w s t) ≤ coord e (pos w s (t+1)) + 1 ∧
    coord e (pos w s (t+1)) ≤ coord e (pos w s t) + 1 := by
  rw [next_pos]
  cases e <;> cases dir w s (t+1) <;> simp only [coord,neighbour] <;> omega

def delta (p q : Cell) : Cell := (q.1-p.1,q.2-p.2)

theorem shifted (p q : Cell) : q = shift (delta p q) p := by
  apply Prod.ext <;> simp only [shift,delta] <;> omega

/-- Board equality on a fixed half-space, in the frame of the earlier walk. -/
structure Match (w : Word) (s : State) (e : Side) (h : Int) (v : Cell) (a b : Nat) : Prop where
  site : pos w s b = shift v (pos w s a)
  heading : dir w s b = dir w s a
  tape : ∀ z, h ≤ coord e z → ink w s b (shift v z) = ink w s a z

variable {w : Word} {s : State} {e : Side} {h : Int} {v : Cell} {a b p : Nat}

theorem Match.read (m : Match w s e h v a b) (inside : h ≤ coord e (pos w s a)) :
    old w s b = old w s a := by
  change ink w s b (pos w s b) = ink w s a (pos w s a)
  rw [m.site,m.tape _ inside]

/-- This step is also valid when the head is outside the region, provided
the old reads agree. Thus the encoded history can include excursions. -/
theorem Match.advance (m : Match w s e h v a b) (r : old w s b = old w s a) :
    Match w s e h v (a+1) (b+1) := by
  have d : dir w s (b+1) = dir w s (a+1) := by
    rw [next_dir,next_dir w s a,m.heading,r]
  refine ⟨?_,d,?_⟩
  · rw [next_pos,next_pos w s a,d,m.site,shift_neighbour]
  intro z hz
  rw [next_ink,next_ink w s a,r,m.site,m.tape z hz]
  have iff : shift v z = shift v (pos w s a) ↔ z = pos w s a :=
    ⟨shift_injective v,congrArg (shift v)⟩
  simp only [iff]

theorem Match.history (m : Match w s e h v a b) (l : Nat)
    (reads : ∀ i < l, old w s (b+i) = old w s (a+i)) :
    Match w s e h v (a+l) (b+l) := by
  induction l with
  | zero => exact m
  | succ i ih =>
    exact (ih (fun j hj => reads j (by omega))).advance (reads i (by omega))

/-- Every later aligned block stays in the forward half-space. We prove
this one physical step at a time, carrying the translated tape itself. -/
theorem replay (hp : 0 < p) (move : 0 < coord e v)
    (start : Match w s e h v a (a+p))
    (stay : ∀ t, a ≤ t → t < a+p → h ≤ coord e (pos w s t)) :
    Repeats w s a p v := by
  have run : ∀ t, a ≤ t → Match w s e h v t (t+p) ∧ h ≤ coord e (pos w s t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      constructor
      · by_cases eq : t = a
        · subst t; exact start
        obtain ⟨m,x⟩ := ih (t-1) (by omega) (by omega)
        have next := m.advance (m.read x)
        rwa [show t-1+p+1 = t+p by omega, show t-1+1 = t by omega] at next
      · by_cases early : t < a+p
        · exact stay t ht early
        obtain ⟨m,x⟩ := ih (t-p) (by omega) (by omega)
        have z := m.site
        rw [Nat.sub_add_cancel (by omega : p ≤ t)] at z
        rw [z,coord_shift]
        omega
  intro t ht
  obtain ⟨m,x⟩ := run t ht
  exact ⟨m.site,m.heading,m.read x⟩

end TurmiteLean.Highways.Velocity
