import West

/-!
Westward sweeps with an arbitrarily long intervening walk.
All times in this file are physical times of the literal LRRLL walker.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.West
open Memory Short

def visitsFrom (s : State) (p : Cell) (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => visitsFrom s p a t + if pos LRRLL s (a+t) = p then 1 else 0

theorem untouched {s : State} {p : Cell} {a t : Nat}
    (h : visitsFrom s p a t = 0) :
    ink LRRLL s (a+t) p = ink LRRLL s a p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [visitsFrom] at h
    have e : pos LRRLL s (a+t) ≠ p := by
      intro z; rw [ite_eq_left z] at h; omega
    have z : visitsFrom s p a t = 0 := by omega
    change (if p = pos LRRLL s (a+t) then _ else ink LRRLL s (a+t) p) = _
    rw [ite_eq_right (Ne.symm e), ih z]

theorem survives {s : State} {p : Cell} {a t : Nat}
    (one : ink LRRLL s a p = 1) (h : visitsFrom s p a t ≤ 1) :
    ink LRRLL s (a+t) p = 1 ∨ ink LRRLL s (a+t) p = 2 := by
  induction t with
  | zero => exact Or.inl one
  | succ t ih =>
    rw [visitsFrom] at h
    change (if p = pos LRRLL s (a+t) then (old LRRLL s (a+t)+1)%5
       else ink LRRLL s (a+t) p) = 1 ∨ _
    by_cases e : p = pos LRRLL s (a+t)
    · right
      rw [ite_eq_left e.symm] at h
      have k : visitsFrom s p a t = 0 := by omega
      have f : old LRRLL s (a+t) = ink LRRLL s (a+t) p := by rw [e];rfl
      change (if p = pos LRRLL s (a+t) then (old LRRLL s (a+t)+1)%5
       else ink LRRLL s (a+t) p) = 2
      rw [ite_eq_left e,f,untouched k,one]
    · have u : ink LRRLL s (a+t.succ) p = ink LRRLL s (a+t) p := by
        change (if p = pos LRRLL s (a+t) then _ else ink LRRLL s (a+t) p) = _
        rw [ite_eq_right e]
      rw [ite_eq_right e,u]
      exact ih (by omega)

/-- A west-facing return to a 1 under a 0 forces the next two steps. -/
theorem corner {s : State} {t : Nat} {x y : Int}
    (p : AtPose s t x y .west)
    (one : ink LRRLL s t (x,y) = 1)
    (zero : ink LRRLL s t (x,y+1) = 0) :
    AtPose s (t+1) x (y+1) .north ∧
    AtPose s (t+2) (x-1) (y+1) .west ∧
    ink LRRLL s (t+2) (x,y) = 2 := by
  have e : turnAt s t = .right := by rw [turnAt, read_here p,one]; rfl
  have q : AtPose s (t+1) x (y+1) .north := move p e
  have a : turnAt s (t+1) = .left := by
    rw [turnAt,read_here q,preserve p _ _ (by simp <;> omega),zero];rfl
  refine ⟨q,move q a,?_⟩
  rw [preserve q _ _ (by simp <;> omega)]
  change (if (x,y) = pos LRRLL s t then (old LRRLL s t+1)%5 else _) = 2
  rw [ite_eq_left p.1.symm,read_here p,one]

/-- Only the top cell and the stopper must avoid a second read after the
sweep is laid. Other cells may each be touched once. The return itself
and the two blank exterior conditions remain explicit hypotheses. -/
theorem transfer {s : State} {n t : Nat} {x y : Int}
    (h : Strip s x y n) (z : ∀ v : Int, s.symbols (x,v) = 0)
    (p : AtPose s (4*n+2+t) x y .west)
    (a : ink LRRLL s (4*n+2+t) (x,y+1) = 0)
    (b : ∀ v : Int, ink LRRLL s (4*n+2+t) (x-1,v) = 0)
    (top : visitsFrom s (x,y) (4*n+2) t = 0)
    (stop : visitsFrom s (x,y-2*n-2) (4*n+2) t = 0)
    (rest : ∀ v : Int, y-2*n-2 < v → v < y → visitsFrom s (x,v) (4*n+2) t ≤ 1) :
    let u := walk LRRLL s (4*n+2+t+2)
    Strip u (x-1) (y+1) (n+1) ∧
    (∀ v : Int, u.symbols (x-1,v) = 0) ∧
    u.symbols (x,y-2*n-2) = 0 := by
  let j := 4*n+2+t
  obtain ⟨ones,last⟩ := prepares h z
  have first : ink LRRLL s j (x,y) = 1 := (untouched top).trans (ones y (by omega) (by omega))
  obtain ⟨q,r,w⟩ := corner p first a
  let u := walk LRRLL s (j+2)
  have clear (v : Int) : u.symbols (x-1,v) = 0 := by
    change ink LRRLL s (j+2) _ = _
    rw [preserve q _ _ (by simp <;> omega),preserve p _ _ (by simp <;> omega), b]
  have below (v : Int) (hv : v < y) : u.symbols (x,v) = ink LRRLL s j (x,v) := by
    change ink LRRLL s (j+2) _ = _
    rw [preserve q _ _ (by simp <;> omega),preserve p _ _ (by simp <;> omega)]
  have good (v : Int) (lo : y-2*n-2 < v) (hi : v ≤ y) :
      letter LRRLL (u.symbols (x,v)) = .right := by
    by_cases e : v=y
    · subst v
      have k : u.symbols (x,y) = 2 := w
      rw [k];rfl
    have lt : v < y := by omega
    rw [below _ lt]
    rcases survives (ones v lo hi) (rest v lo lt) with k|k <;> rw [k] <;> rfl
  have e : u.symbols (x,y-2*n-2) = 0 := by
    rw [below _ (by omega)]
    exact (untouched stop).trans last
  change Strip u _ _ _ ∧ _
  refine ⟨⟨r,?_⟩,clear,e⟩
  intro i hi
  constructor
  · unfold Outer
    rw [clear,clear]; exact ⟨rfl,rfl⟩
  · unfold Inner
    rw [show x-1+1=x by omega]
    exact ⟨good _ (by omega) (by omega),good _ (by omega) (by omega)⟩

end TurmiteLean.Highways.West
