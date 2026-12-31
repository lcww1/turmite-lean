import MirrorProbability.Layers

/-! Crossings between two adjacent levels of the half-plane. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

namespace Strip

def raiseP (p : Position) : Position := ((p.1.1,p.1.2+1),p.2)
def high (i : ℤ) := raiseP (entry i)
def low (i : ℤ) := raiseP (exitPort i)
def Esc (x : Tiles) (i : ℤ) := ¬∃ j, Arc x i j
def hit (x : Tiles) (i : ℤ) (n : ℕ) (j : ℤ) := Path x (entry i) n (high j)
def feeds (x : Tiles) (i j : ℤ) := ∃ n, hit x i n j

theorem raise_route (x : Tiles) (p : Position) :
    route x (raiseP p) = raiseP (route (liftRow x) p) := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  cases s <;> cases e : x (a,b+1) <;>
    simp [route,raiseP,liftRow,e,other,Parity.turn,Parity.turnRight,Parity.turnLeft,neighbour]

theorem raise_path {x : Tiles} {p q : Position} {n : ℕ} (h : Path (liftRow x) p n q) :
    Path x (raiseP p) n (raiseP q) := by
  induction h with
  | nil => exact .nil _
  | cons up _ ih =>
    apply Path.cons
    · simp only [raiseP];omega
    · rw [raise_route];exact ih

theorem exit_data {x : Tiles} {p : Position} {i j : ℤ} {m n : ℕ}
    (a : Path x p m (exitPort i)) (b : Path x p n (exitPort j)) :
    m = n ∧ i = j := by
  have len {p q r : Position} {m n : ℕ}
      (h : Path x p m q) (g : Path x p n r) (l : q.1.2 < 0) (k : r.1.2 < 0) : m = n := by
    induction h generalizing n with
    | nil => cases g with
      | nil => rfl
      | cons h _ => omega
    | cons _ _ ih => cases g with
      | nil => omega
      | cons _ g => exact congrArg Nat.succ (ih g l)
  exact ⟨len a b (by simp [exitPort]) (by simp [exitPort]),
    congrArg (fun z : Position => z.1.1) (a.unique b (by simp [exitPort]) (by simp [exitPort]))⟩

theorem hit_back {x : Tiles} {i j : ℤ} {n : ℕ} (h : hit x i n j) :
    Path x (low j) n (exitPort i) := by
  have e : back (high j) = low j := by simp [back,high,entry,raiseP,neighbour,Side.opposite,low,exitPort]
  exact e ▸ (show Path x (back (high j)) n (exitPort i) from by
    rw [← back_entry];exact (Path.reverse h))

theorem hit_unique {x : Tiles} {i k j : ℤ} {n m : ℕ}
    (h : hit x i n j) (e : hit x k m j) : n = m ∧ i = k :=
  exit_data (hit_back h) (hit_back e)

theorem hit_move (x : Tiles) (i : ℤ) (n : ℕ) (j k : ℤ) :
    hit (shift k x) i n j ↔ hit x (i+k) n (j+k) := by
  have fw (x : Tiles) (i j k : ℤ) (a : hit (shift k x) i n j) :
      hit x (i+k) n (j+k) := Path.slide a
  refine ⟨fw x i j k,fun h => ?_⟩
  have e : shift (-k) (shift k x) = x := by funext c; simp [shift,move]
  rw [← e] at h
  simpa using fw (shift k x) _ _ (-k) h

theorem esc_move (x : Tiles) (i k : ℤ) : Esc (shift k x) i ↔ Esc x (i+k) := by
  unfold Esc
  apply not_congr
  constructor
  · rintro ⟨j,a⟩;exact ⟨_,a.slide⟩
  · rintro ⟨j,a⟩;exact ⟨j-k,(arc_move _ _ _ _).mpr (by simpa using a)⟩

theorem arc_meas (i j : ℤ) : MeasurableSet {x | Arc x i j} := by
  simp only [Arc,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => path_meas _ _ _

theorem esc_meas (i : ℤ) : MeasurableSet {x | Esc x i} := by
  change MeasurableSet {x | ∃ j, Arc x i j}ᶜ
  simp only [Set.ofPred_exists]
  exact (MeasurableSet.iUnion fun j => arc_meas _ _).compl

theorem feeds_meas (i j : ℤ) : MeasurableSet {x | feeds x i j} := by
  simp only [feeds,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => path_meas _ _ _

def Outside (x : Tiles) (p : Position) := ∃ n j, Path x p n (exitPort j)

theorem outside_tail {x : Tiles} {p q : Position} {n : ℕ} (h : Path x p n q)
    (e : Outside x p) : Outside x q := by
  induction h with
  | nil => exact e
  | cons up _ ih =>
    obtain ⟨_,_,a⟩ := e
    apply ih
    cases a with
    | nil => simp [exitPort] at up
    | cons _ b => exact ⟨_,_,b⟩

theorem esc_up {x : Tiles} {i : ℤ} (a : Esc (liftRow x) i) : ¬ Outside x (high i) := by
  have down (p : Position) (pos : 0 ≤ p.1.2) {m : ℕ} {j : ℤ}
      (h : Path x (raiseP p) m (exitPort j)) : Outside (liftRow x) p := by
    induction m generalizing p with
    | zero =>
      have eq0 {p q : Position} (b : Path x p 0 q) : p = q := by cases b;rfl
      have eq := eq0 h
      have := congrArg (fun q : Position => q.1.2) eq
      simp only [raiseP,exitPort] at this
      omega
    | succ m ih =>
      have r : Path x (raiseP (route (liftRow x) p)) m (exitPort j) := by
        rw [← raise_route];cases h with | cons _ t => exact t
      by_cases up : 0 ≤ (route (liftRow x) p).1.2
      · obtain ⟨n,k,g⟩ := ih _ up r
        exact ⟨n+1,k,.cons pos g⟩
      · obtain ⟨k,e⟩ := route_exit (liftRow x) p pos (by omega)
        exact ⟨1,k,.cons pos (by rw [e];exact .nil _)⟩
  rintro ⟨m,j,h⟩
  obtain ⟨n,k,g⟩ := down (entry i) (by simp [entry]) h
  exact a ⟨k,n,g⟩

theorem esc_iff (x : Tiles) (i : ℤ) : Esc x i ↔ ¬Outside x (entry i) := by
  unfold Esc Arc Outside
  exact not_congr (by rw [exists_comm])

/-- From a vertical arrival in row zero, the next two steps either exit
the strip or go up to row one. -/
theorem row_pair (x : Tiles) (p : Position) (hp : p.1.2 = 0)
    (v : p.2 = .north ∨ p.2 = .south) (no : ¬Outside x p) :
    ∃ j, Path x p 2 (high j) := by
  have path : Path x p 2 (route x (route x p)) := by
    refine .cons (by omega) (.cons ?_ (.nil _))
    obtain ⟨⟨a,b⟩,d⟩ := p
    simp only at v hp
    subst b
    rcases v with rfl|rfl <;> cases e : x (a,0) <;>
      simp [route,neighbour,Parity.turn,Parity.turnRight,Parity.turnLeft,e]
  have eq : (∃ j, route x (route x p) = high j) ∨
      (∃ j, route x (route x p) = exitPort j) := by
    obtain ⟨⟨a,b⟩,d⟩ := p
    simp only at v hp
    subst b
    rcases v with rfl|rfl <;> cases e : x (a,0) <;>
      cases l : x (a-1,0) <;> cases r : x (a+1,0) <;>
      simp [route,neighbour,Parity.turn,Parity.turnRight,Parity.turnLeft,other,e,l,r,high,
        raiseP,entry,exitPort]
  rcases eq with ⟨j,h⟩ | ⟨j,h⟩
  · exact ⟨j,h ▸ path⟩
  · exact (no ⟨2,j,h ▸ path⟩).elim

theorem last_cross {x : Tiles} {i : ℤ} (e : Esc x i)
    (bound : ∀ᶠ n in atTop, ¬∃ j, hit x i n j) :
    ∃ j, feeds x i j ∧ Esc (liftRow x) j := by
  by_contra bad
  have many (N : ℕ) : ∃ n j, N ≤ n ∧ hit x i n j := by
    induction N with
    | zero =>
      obtain ⟨j,g⟩ := row_pair x (entry i) rfl (.inl rfl) ((esc_iff x i).mp e)
      exact ⟨2,j,by omega,g⟩
    | succ N ih =>
      obtain ⟨n,j,h,g⟩ := ih
      have fin : ¬Esc (liftRow x) j := fun a => bad ⟨j,⟨n,g⟩,a⟩
      obtain ⟨k,m,t⟩ := not_not.mp fin
      have p : Path x (entry i) (n+m) (low k) := Path.cat g (raise_path t)
      obtain ⟨d,b⟩ := row_pair x (low k) rfl (.inr rfl)
        (fun a => (esc_iff x i).mp e (by
          obtain ⟨l,z,y⟩ := a
          exact ⟨_,_,p.cat y⟩))
      exact ⟨n+m+2,d,by omega,p.cat b⟩
  obtain ⟨N,u⟩ := eventually_atTop.1 bound
  obtain ⟨n,j,h,g⟩ := many N
  exact u n h ⟨j,g⟩

end Strip

end
end TurmiteLean.Redraw.Probability.Ports
