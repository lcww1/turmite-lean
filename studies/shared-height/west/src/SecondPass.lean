import Transfer
import OldTrips
/-! Effect of a second ascending pass. Geometry in literal LRRLL coordinates.
No assertion that the radius-54 landing will occur. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace TurmiteLean.Highways.West
open Memory Short Finset

def Pairs (s : State) (n : Nat) :=
  ∀ j : Nat, j < n →
    turnAt s (4*j) = .left ∧ turnAt s (4*j+1) = .left ∧
    turnAt s (4*j+2) = .right ∧ turnAt s (4*j+3) = .right

theorem fourth {s : State} {t : Nat} {x y : Int}
    (h : AtPose s t x y .west) (b : Below s t x y)
    (e : Outer s x y) (n : turnAt s (t+2) = .right) :
    AtPose s (t+3) (x+1) (y-2) .south ∧
      old LRRLL s (t+3) = s.symbols (x+1,y-2) := by
  obtain ⟨_,_,p,q,_⟩ := edge h b e
  have u : AtPose s (t+3) (x+1) (y-2) .south := by
    have v : AtPose s (t+3) (x+1) (y-1-1) .south := move q n
    rwa [show y-1-1=y-2 by omega] at v
  refine ⟨u,?_⟩
  rw [read_here u,preserve q _ _ (by simp),
    preserve p _ _ (by simp),preserve h _ _ (by simp),b _ _ (by omega)]

/-- The inner symbols are necessary too. No assumption that this is a first
arrival on an empty outer column is required to read them back. -/
theorem strip_iff_pairs {s : State} {x y : Int} {n : Nat} (start : AtPose s 0 x y .west) :
    Strip s x y n ↔ Pairs s n := by
  constructor
  · intro h j l
    obtain ⟨a,b,c,d,_⟩ := strip_turns h j l
    exact ⟨a,b,c,d⟩
  intro w
  induction n with
  | zero => exact ⟨start,fun j a => by omega⟩
  | succ j ih =>
    have prev := ih (fun i m => w i (by omega))
    obtain ⟨p,b⟩ := reach prev j le_rfl
    obtain ⟨l,m,r,z⟩ := w j (Nat.lt_succ_self j)
    have q : AtPose s (4*j+1) x (y-2*j-1) .south := move p l
    have e : Outer s x (y-2*j) := by
      rw [turnAt, read_here p,b _ _ (by omega)] at l
      rw [turnAt, read_here q,preserve p _ _ (by simp),b _ _ (by omega)] at m
      exact ⟨l,m⟩
    have a := (edge p b e).2.2.2.2
    have u := (fourth p b e r).2
    rw [turnAt,a] at r
    rw [turnAt,u] at z
    refine ⟨start,?_⟩
    intro i h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with g|g
    · subst i; exact ⟨e,r,z⟩
    exact prev.2 i g

theorem visits_colour {s : State} {a : Nat} {p : Cell}
    (start : ink LRRLL s a p = 3) (n : Nat) :
    ink LRRLL s (a+n) p = (3+visitsFrom s p a n)%5 := by
  induction n with
  | zero => rw [Nat.add_zero,start,visitsFrom]
  | succ n ih =>
    change (if p = pos LRRLL s (a+n) then (old LRRLL s (a+n)+1)%5
      else ink LRRLL s (a+n) p) = _
    rw [visitsFrom]
    by_cases z : pos LRRLL s (a+n) = p
    · have e : old LRRLL s (a+n) = ink LRRLL s (a+n) p := by rw [← z];rfl
      rw [ite_eq_left z.symm,ite_eq_left z,e,ih]
      omega
    rw [ite_eq_right (Ne.symm z),ite_eq_right z,ih,Nat.add_zero]

theorem right_again {s : State} {a : Nat} {p : Cell}
    (start : ink LRRLL s a p = 3) (n : Nat) :
    letter LRRLL (ink LRRLL s (a+n) p) = .right ↔
      visitsFrom s p a n % 5 = 3 ∨ visitsFrom s p a n % 5 = 4 := by
  rw [visits_colour start n]
  generalize visitsFrom s p a n = r
  rw [Nat.add_mod]
  generalize h : r%5 = m
  have v : m < 5 := by omega
  interval_cases m <;> decide +kernel

noncomputable def bandSite (i : Nat) : Cell := (-53,27-(i:Int))
def repainted (s : State) (a : Nat) :=
  ∀ i < 50, ink LRRLL s a (bandSite i) = 3

theorem needed_symbols {s : State} (h : Strip s (-54) 33 28) {i : Nat} (l : i < 50) :
    letter LRRLL (s.symbols (bandSite i)) = .right := by
  let j := (i+5)/2
  obtain ⟨x,y⟩ := (h.2 j (by dsimp [j];omega)).2
  have q : bandSite i = ((-54:Int)+1,33-2*(j:Int)-1) ∨
      bandSite i = ((-54:Int)+1,33-2*(j:Int)-2) := by
    simp only [bandSite,Prod.mk.injEq]
    dsimp [j]
    omega
  rcases q with e|e
  · rw [e];exact x
  rw [e];exact y

theorem required_revisits {s : State} {a n : Nat} (h : repainted s a)
    (pose : AtPose (walk LRRLL s (a+n)) 0 (-54) 33 .west)
    (target : Pairs (walk LRRLL s (a+n)) 28) :
    (∀ i < 50, visitsFrom s (bandSite i) a n % 5 = 3 ∨ visitsFrom s (bandSite i) a n % 5 = 4) ∧
    150 ≤ ∑ i ∈ range 50, visitsFrom s (bandSite i) a n := by
  have u := (strip_iff_pairs pose).mpr target
  have z (i : Nat) (l : i < 50) :=
    (right_again (h i l) n).mp (needed_symbols u l)
  refine ⟨z,?_⟩
  calc
    150 = ∑ _i ∈ range 50, (3:Nat) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i l
      have := z i (mem_range.mp l)
      omega

/-- If the two top blocks remain ready but the first overwritten symbol
is still three, the third block must differ at its last turn. -/
theorem turn_eleven {s : State} (a : Strip s (-54) 33 2) (out : Outer s (-54) 29)
    (before : letter LRRLL (s.symbols (-53,28)) = .right)
    (old3 : s.symbols (-53,27) = 3) :
    Pairs s 2 ∧ turnAt s 8 = .left ∧ turnAt s 9 = .left ∧
    turnAt s 10 = .right ∧ turnAt s 11 = .left ∧
    AtPose s 11 (-53) 27 .south ∧ AtPose s 12 (-52) 27 .east := by
  obtain ⟨p,b⟩ := reach a 2 le_rfl
  obtain ⟨l,m,_,_,k⟩ := edge p b out
  have r : turnAt s 10 = .right := by rw [turnAt,k];exact before
  obtain ⟨x,y⟩ := fourth p b out r
  have v : turnAt s 11 = .left := by
    change old LRRLL s 11 = s.symbols (-53,27) at y
    rw [turnAt,y,old3]
    rfl
  exact ⟨(strip_iff_pairs a.1).mp a,l,m,r,v,x,move x v⟩

/-- Leave the other inner cells and the blank outer column explicit.
Under those local hypotheses every one of the 50 congruences is also sufficient. -/
theorem repair_iff {s : State} {a n : Nat} (h : repainted s a)
    (pose : AtPose (walk LRRLL s (a+n)) 0 (-54) 33 .west)
    (bare : ∀ y : Int, ink LRRLL s (a+n) (-54,y) = 0)
    (ends : ∀ y : Int, (28 ≤ y ∧ y ≤ 32) ∨ y = -23 →
      letter LRRLL (ink LRRLL s (a+n) (-53,y)) = .right) :
    Pairs (walk LRRLL s (a+n)) 28 ↔
      ∀ i < 50, visitsFrom s (bandSite i) a n % 5 = 3 ∨ visitsFrom s (bandSite i) a n % 5 = 4 := by
  refine ⟨fun target => (required_revisits h pose target).1,?_⟩
  intro ready
  have col (y : Int) (l : -23 ≤ y) (u : y ≤ 32) :
      letter LRRLL (ink LRRLL s (a+n) (-53,y)) = .right := by
    by_cases b : (28 ≤ y ∧ y ≤ 32) ∨ y = -23
    · exact ends y b
    let i := (27-y).toNat
    have k : i < 50 := by dsimp [i];omega
    have e : bandSite i = (-53,y) := by
      unfold bandSite
      have eq : 27-(i:Int) = y := by dsimp [i];omega
      rw [eq]
    rw [← e]
    exact (right_again (h i k) n).mpr (ready i k)
  apply (strip_iff_pairs pose).mp
  refine ⟨pose,?_⟩
  intro j l
  have left (y : Int) : letter LRRLL ((walk LRRLL s (a+n)).symbols (-54,y)) = .left := by
    change letter LRRLL (ink LRRLL s (a+n) (-54,y)) = _
    rw [bare]
    rfl
  exact ⟨⟨left _,left _⟩,col (33-2*(j:Int)-1) (by omega) (by omega),
    col (33-2*(j:Int)-2) (by omega) (by omega)⟩

end TurmiteLean.Highways.West
