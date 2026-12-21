import Bounds
namespace Sweeper.Memory
set_option maxRecDepth 100000
attribute [local irreducible] S

theorem timeBounds (n : Nat) : n*n ≤ S n ∧ S n ≤ 12*(n*n)+1070*n := by
  induction n with
  | zero => unfold S;exact ⟨by decide,by decide⟩
  | succ n ih =>
    have := seedCap n
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem interval (n k : Nat) :
    S (n+k) ≤ S n + k*(24*(n+k)+1082) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := (seedCap (n+k)).2
    rw [show n+k.succ=n+k+1 by omega,Nat.succ_mul,show 24*(n+k+1)+1082=24*(n+k)+1082+24 by omega,
      Nat.mul_add k (24*(n+k)+1082)]
    omega

theorem windowBound {n : Nat} (h : 60≤n) : S (n+17)-S (n-16) ≤ 1612*n := by
  have f := interval (n-16) 33
  rw [show n-16+33=n+17 by omega] at f
  omega

def Values (s : PSt) (t l r g : Nat) :=
  Count s t l ∧ MaxRadius s t r ∧ MaxGap s t g

theorem realised {n t : Nat} (h : 2≤n) (l : S n ≤ t) (u : t < S (n+1)) :
    ∃ a r g, Values prepared t a r g := by
  obtain ⟨⟨r,c⟩,⟨g,d⟩⟩ := peaks h l u
  exact ⟨_,r,g, complete l u,c,d⟩

theorem cycleBounds {n t a r g : Nat} (h : 60≤n) (l : S n ≤ t) (u : t < S (n+1))
    (v : Values prepared t a r g) :
    2*n-1 ≤ a ∧ a ≤ 1612*n ∧ n-1 ≤ r ∧ 2*r ≤ g ∧ g ≤ 1612*n := by
  have count := countBounds (by omega) l u v.1
  have radii := spread (by omega) l u v.2.1 v.2.2
  have := windowBound h
  have := seedMono (show n-16 ≤ n by omega)
  omega

/- Square-root growth, stated using integer inequalities only. -/
def RootSize (t m : Nat) := t ≤ 256*(m*m) ∧ m*m ≤ 2598544*t
def OrderAt (s : PSt) (t : Nat) :=
  (∃ a r g, Values s t a r g) ∧
  ∀ a r g, Values s t a r g → RootSize t a ∧ RootSize t r ∧ RootSize t g

theorem large {n t m t' : Nat} (h : 60≤n) (l : S n ≤ t) (u : t < S (n+1))
    (low : n-1 ≤ m) (high : m ≤ 1612*n) (c : t≤t') (d : t' ≤ 2*t) : RootSize t' m := by
  have lo := (timeBounds n).1
  have hi := (timeBounds (n+1)).2
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hi
  have s := Nat.mul_le_mul (show 60≤n by omega) (Nat.le_refl n)
  have bound : t ≤ 32*(n*n) := by omega
  have z := Nat.mul_le_mul (show n≤2*m by omega) (show n≤2*m by omega)
  have y := Nat.mul_le_mul high high
  rw [Nat.mul_mul_mul_comm 2 m 2 m] at z
  rw [Nat.mul_mul_mul_comm 1612 n 1612 n] at y
  unfold RootSize
  omega

theorem goodCycle {n t : Nat} (_l : S n ≤ t) (u : t < S (n+1)) (h : S 60 ≤ t) : 60 ≤ n := by
  by_cases b : n+1 ≤ 60
  · have := seedMono b; omega
  omega

theorem rootAll {t t' a r g : Nat} (h : S 60 ≤ t) (c : t≤t') (d : t' ≤ 2*t)
    (v : Values prepared t a r g) :
    RootSize t' a ∧ RootSize t' r ∧ RootSize t' g := by
  obtain ⟨n,l,u⟩ := seedBracket t
  have hn := goodCycle l u h
  have b := cycleBounds hn l u v
  exact ⟨large hn l u (by omega) (by omega) c d,large hn l u (by omega) (by omega) c d,
    large hn l u (by omega) (by omega) c d⟩

theorem preparedOrder (t : Nat) (h : S 60 ≤ t) : OrderAt prepared t := by
  obtain ⟨n,l,u⟩ := seedBracket t
  have := goodCycle l u h
  exact ⟨realised (by omega) l u,fun _ _ _ => rootAll h (by omega) (by omega)⟩

theorem shiftValues (e : Entry) (p : Prefix) {t : Nat} (h : 1864≤t) :
    Values real (D+t) = Values prepared t := by
  obtain ⟨c,r,g⟩ := sameMeasures e p t h
  funext a b f
  unfold Values;rw [c,r,g]

theorem blankOrder (e : Entry) (p : Prefix) (T : Nat) (h : 2*D ≤ T) : OrderAt real T := by
  have l : S 60 ≤ D := by have := (timeBounds 60).2;unfold D;omega
  have hi : 1864≤D := by decide
  have u : T = D+(T-D) := by omega
  have f := shiftValues e p (t:=T-D) (by omega)
  rw [← u] at f
  unfold OrderAt
  rw [f]
  exact ⟨(preparedOrder _ (by omega : S 60 ≤ T-D)).1,fun _ _ _ => rootAll (by omega) (by omega) (by omega)⟩
end Sweeper.Memory
#print axioms Sweeper.Memory.preparedOrder
#print axioms Sweeper.Memory.blankOrder
