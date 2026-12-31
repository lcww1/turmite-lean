import Corner.HalfLap
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000

/-! An integer potential on grid vertices. A vertex is indexed by the cell
immediately north-east of it. Sum the signed crossings of an eastward ray. -/

def a : Cell := (0,0)
def b : Cell := (1,0)
def c : Cell := (1,-1)
def d : Cell := (0,-1)
def ea : Position := (b,.east)
def so : Position := (c,.south)
def we : Position := (d,.west)
def da : Position := (a,.south)
def wb : Position := (b,.west)

def leftV : Position → Cell
  | ((x,y),.north) => (x,y)
  | ((x,y),.east) => (x,y+1)
  | ((x,y),.south) => (x+1,y+1)
  | ((x,y),.west) => (x+1,y)
def rightV : Position → Cell
  | ((x,y),.north) => (x+1,y)
  | ((x,y),.east) => (x,y)
  | ((x,y),.south) => (x,y+1)
  | ((x,y),.west) => (x+1,y+1)

def ray (v : Cell) : Position → Int
  | ((x,y),.north) => if v.1 ≤ x ∧ v.2 = y then 1 else 0
  | ((x,y),.south) => if v.1 ≤ x ∧ v.2 = y+1 then -1 else 0
  | _ => 0
def beam (v : Cell) : Position → Int
  | ((x,y),.east) => if v.1 = x ∧ v.2 ≤ y then -1 else 0
  | ((x,y),.west) => if v.1 = x+1 ∧ v.2 ≤ y then 1 else 0
  | _ => 0

def quad (v x : Cell) : Int := if v.1 ≤ x.1 ∧ v.2 ≤ x.2 then 1 else 0

theorem gradient (v : Cell) (p : Position) :
    ray v p - beam v p = quad v p.1 - quad v (neighbour p.1 p.2.opposite) := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  cases s <;> simp only [ray,beam,quad,neighbour,Side.opposite] <;> (repeat' split) <;> omega

def total (r : Cell → Rotor) (f : Position → Int) : Nat → Int
  | 0 => 0
  | i+1 => total r f i + f (follow r home i)

variable {r : Cell → Rotor} {L : Nat}

theorem balance (v : Cell) (r : Cell → Rotor) (i : Nat) :
    total r (ray v) i - total r (beam v) i =
      quad v (neighbour (follow r home i).1 (follow r home i).2.opposite) -
      quad v (neighbour home.1 home.2.opposite) := by
  induction i with
  | zero => simp [total,follow]
  | succ i ih =>
    have back : ∀ (x : Cell) (s : Side), neighbour (neighbour x s) s.opposite = x := by
      rintro ⟨x,y⟩ s; cases s <;> simp [neighbour,Side.opposite]
    have := gradient v (follow r home i)
    simp only [total,follow,next,back]
    omega

def pot (r : Cell → Rotor) (L : Nat) (v : Cell) := total r (ray v) L
def probe (p : Position) : Cell → Position → Int :=
  if p.2 = .north ∨ p.2 = .south then ray else beam

theorem probe_eq (C : Closed r L) (p : Position) (v : Cell) :
    total r (probe p v) L = pot r L v := by
  have h := balance v r L
  rw [C.back] at h
  unfold probe pot
  split <;> omega

theorem localGap {p q : Position} (hp : Proper p) (hq : Proper q) :
    probe p (leftV p) q - probe p (rightV p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  obtain ⟨⟨u,v⟩,t⟩ := q
  cases s <;> cases t <;>
    simp [Proper,probe,leftV,rightV,ray,beam] at hp hq ⊢ <;> (repeat' split) <;> omega

theorem partialGap (C : Closed r L) {p : Position} (hp : Proper p) (i : Nat) (hi : i ≤ L) :
    total r (probe p (leftV p)) i - total r (probe p (rightV p)) i =
      (ind (Seen r i p) : Int) := by
  induction i with
  | zero =>
    rw [ind_false (by simp [Seen] : ¬ Seen r 0 p)]; rfl
  | succ i ih =>
    have H := ih (by omega)
    have G := localGap hp (proper_follow r i)
    simp only [total]
    by_cases e : follow r home i = p
    · have no : ¬ Seen r i p := by
        rintro ⟨j,hj,h⟩
        have := C.distinct (by omega) (by omega) (h.trans e.symm)
        omega
      rw [ind_false no] at H
      rw [ind_true (show Seen r (i+1) p from ⟨i,by omega,e⟩)]
      rw [ite_eq_left e] at G
      omega
    · rw [ite_eq_right e] at G
      rw [ind_congr (show Seen r (i+1) p ↔ Seen r i p by simp [seen_succ,e])]
      omega

theorem gap (C : Closed r L) {p : Position} (hp : Proper p) :
    pot r L (leftV p) - pot r L (rightV p) = (ind (OnContour r p) : Int) := by
  have H := partialGap C hp L (by omega)
  rwa [probe_eq C,probe_eq C,ind_congr C.seen_iff] at H

theorem along (C : Closed r L) {p : Position} (hp : OnContour r p) :
    pot r L (rightV (next r p)) = pot r L (rightV p) := by
  have H := gap C hp.proper
  have hn := C.on_next.mpr hp
  have G := gap C hn.proper
  rw [ind_true hp] at H
  rw [ind_true hn] at G
  have e : leftV (next r p) = leftV p ∨ rightV (next r p) = rightV p := by
    obtain ⟨⟨x,y⟩,s⟩ := p
    cases s <;> cases h : r (x,y) <;>
      simp [next,h,Parity.turn,Parity.turnLeft,Parity.turnRight,leftV,rightV,neighbour]
  rcases e with he|he
  · rw [he] at G; omega
  · rw [he]

theorem onRight (C : Closed r L) {p : Position} (hp : OnContour r p) :
    pot r L (rightV p) = pot r L (rightV home) := by
  obtain ⟨i,rfl⟩ := hp
  induction i with
  | zero => rfl
  | succ i ih => exact (along C (show OnContour r (follow r home i) from ⟨i,rfl⟩)).trans ih

/-- The unused-side obstruction. No reflection assumption is required. -/
theorem westForcesSouth (C : Closed r L) (h : OnContour r wb) : OnContour r so := by
  have G := gap C h.proper
  rw [ind_true h,onRight C h] at G
  have H := gap C (p := so) (by simp [Proper,so,c])
  change pot r L (leftV wb) - pot r L (rightV home) = _ at H
  apply Classical.byContradiction
  intro bad
  rw [ind_false bad] at H
  omega

end TurmiteLean.EvenDilation.Corner

