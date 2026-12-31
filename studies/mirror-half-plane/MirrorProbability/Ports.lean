import MirrorProbability.Mixing
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

instance : Countable Side := Function.Injective.countable (f := fun s : Side =>
  match s with | .north => (0:ℕ) | .south => 1 | .east => 2 | .west => 3)
  (by intro a b;cases a <;> cases b <;> decide)

def other : Rotor → Rotor | .left => .right | .right => .left
theorem other_other (r : Rotor) : other (other r) = r := by cases r <;> rfl

/-- x is the field of undirected pairings, labelled by the turn on
vertical entry. This convention is invariant under a single-column shift. -/
def route (x : Tiles) (p : Position) : Position :=
  let t := match p.2 with
    | .north | .south => x p.1
    | _ => other (x p.1)
  (neighbour p.1 (Parity.turn t p.2), Parity.turn t p.2)

def directed (x : Tiles) (c : Cell) :=
  if (c.1+c.2)%2 = 0 then x c else other (x c)

theorem oriented (x : Tiles) (p : Position) (h : Proper p) :
    route x p = next (directed x) p := by
  obtain ⟨c,d⟩ := p
  cases d <;> simp [Proper] at h <;> simp [route,next,directed,h]

def back (p : Position) : Position := (neighbour p.1 p.2.opposite,p.2.opposite)
def entry (i : ℤ) : Position := ((i,0),.north)
def exitPort (i : ℤ) : Position := ((i,-1),.south)
def translate (k : ℤ) (p : Position) : Position := (move k p.1,p.2)

theorem undo (x : Tiles) (p : Position) :
    (back (route x p)).1 = p.1 ∧ route x (back (route x p)) = back p := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  cases s <;> cases h : x (a,b) <;>
    simp [route,back,h,other,Parity.turn,Parity.turnRight,Parity.turnLeft,neighbour,Side.opposite]

theorem translate_route (x : Tiles) (k : ℤ) (p : Position) :
    translate k (route (shift k x) p) = route x (translate k p) := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  cases s <;> cases h : x (a+k,b) <;>
    simp [route,translate,shift,move,other,h,Parity.turn,Parity.turnRight,Parity.turnLeft,
      neighbour] <;> omega

theorem back_entry (i : ℤ) : back (entry i) = exitPort i := by
  simp [back,entry,exitPort,neighbour,Side.opposite]
theorem back_exit (i : ℤ) : back (exitPort i) = entry i := by
  simp [back,entry,exitPort,neighbour,Side.opposite]

inductive Path (x : Tiles) : Position → ℕ → Position → Prop where
  | nil (p) : Path x p 0 p
  | cons {p q n} (h : 0 ≤ p.1.2) (rest : Path x (route x p) n q) : Path x p (n+1) q

theorem Path.cat {x : Tiles} {p q u : Position} {n m : ℕ}
    (a : Path x p n q) (b : Path x q m u) : Path x p (n+m) u := by
  induction a with
  | nil => simpa using b
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih b)

theorem Path.reverse {x : Tiles} {p q : Position} {n : ℕ} (a : Path x p n q) :
    Path x (back q) n (back p) := by
  induction a with
  | nil => exact .nil _
  | @cons p q n h _ ih =>
    apply ih.cat (m := 1)
    apply Path.cons
    · rw [(undo x p).1]; exact h
    · rw [(undo x p).2]; exact .nil _

theorem Path.slide {x : Tiles} {p q : Position} {n : ℕ} {k : ℤ}
    (a : Path (shift k x) p n q) : Path x (translate k p) n (translate k q) := by
  induction a with
  | nil => exact .nil _
  | cons h _ ih =>
    apply Path.cons
    · exact h
    rw [← translate_route]
    exact ih

theorem Path.unique {x : Tiles} {p q u : Position} {n m : ℕ}
    (a : Path x p n q) (b : Path x p m u) (hq : q.1.2 < 0) (hu : u.1.2 < 0) : q = u := by
  induction a generalizing m with
  | nil => cases b with
    | nil => rfl
    | cons h _ => omega
  | cons h _ ih => cases b with
    | nil => omega
    | cons _ b => exact ih b hq

theorem Path.span {x : Tiles} {p q : Position} {n : ℕ} (a : Path x p n q) :
    q.1.1 ≤ p.1.1 + (n : ℤ) := by
  induction a with
  | nil => simp
  | @cons p q n h _ ih =>
    have b : (route x p).1.1 ≤ p.1.1+1 := by
      unfold route
      dsimp only
      generalize Parity.turn _ _ = d
      cases d <;> simp [neighbour]
      omega
    omega

theorem Path.proper {x : Tiles} {p q : Position} {n : ℕ} (a : Path x p n q)
    (hp : Proper p) : Proper q := by
  induction a with
  | nil => exact hp
  | cons _ _ ih => apply ih;rw [oriented _ _ hp];exact proper_next _ hp

def Arc (x : Tiles) (i j : ℤ) := ∃ n, Path x (entry i) n (exitPort j)
def Cross (x : Tiles) (i : ℤ) := ∃ j, 0 < j ∧ Arc x i j

theorem Arc.symm {x : Tiles} {i j : ℤ} (a : Arc x i j) : Arc x j i := by
  obtain ⟨n,p⟩ := a
  exact ⟨n,by simpa only [back_exit,back_entry] using p.reverse⟩

theorem Arc.unique {x : Tiles} {i j k : ℤ} (a : Arc x i j) (b : Arc x i k) : j = k := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,q⟩ := b
  exact congrArg (fun u : Position => u.1.1) (p.unique q (by simp [exitPort]) (by simp [exitPort]))

theorem Arc.slide {x : Tiles} {i j k : ℤ} (a : Arc (shift k x) i j) : Arc x (i+k) (j+k) := by
  obtain ⟨n,p⟩ := a
  exact ⟨n,p.slide⟩

theorem arc_move (x : Tiles) (i j k : ℤ) :
    Arc (shift k x) i j ↔ Arc x (i+k) (j+k) := by
  refine ⟨Arc.slide,?_⟩
  intro a
  have h : shift (-k) (shift k x) = x := by funext c; simp [shift,move]
  rw [← h] at a
  simpa using a.slide

theorem Arc.ne {x : Tiles} {i j : ℤ} (a : Arc x i j) : i ≠ j := by
  intro e
  subst j
  have b := (arc_move x 0 0 i).mpr (by simpa using a)
  obtain ⟨_,p⟩ := b
  have z := p.proper proper_home
  simp [exitPort,Proper] at z

theorem path_meas (n : ℕ) (p q : Position) : MeasurableSet {x | Path x p n q} := by
  induction n generalizing p with
  | zero =>
    by_cases e : p = q
    · subst q; simp [Path.nil]
    · have no (x : Tiles) : ¬Path x p 0 q := by intro b; cases b; exact e rfl
      simp [no]
  | succ n ih =>
    by_cases h : 0 ≤ p.1.2
    · have e : {x | Path x p (n+1) q} =
          ⋃ z : Rotor, {x : Tiles | x p.1 = z} ∩ {x | Path x (route (fun _ => z) p) n q} := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
        constructor
        · intro b
          cases b with
          | cons _ r => exact ⟨_,rfl,by simpa only [route] using r⟩
        · rintro ⟨z,hz,r⟩
          subst z
          exact .cons h (by simpa only [route] using r)
      rw [e]
      exact MeasurableSet.iUnion fun z =>
        ((measurable_pi_apply (X := fun _ : Cell => Rotor) p.1)
          (measurableSet_singleton z)).inter (ih _)
    · have no (x : Tiles) : ¬Path x p (n+1) q := by intro b; cases b; contradiction
      simp [no]

theorem cross_meas (i : ℤ) : MeasurableSet {x | Cross x i} := by
  simp only [Cross, Arc, Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.inter
  · by_cases e : 0 < j <;> simp [e]
  · exact MeasurableSet.iUnion (fun n => path_meas _ _ _)

end
end TurmiteLean.Redraw.Probability.Ports
