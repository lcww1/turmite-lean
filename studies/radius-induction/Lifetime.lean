import Ceiling

/-! An old write stays active from the first cut after its departure
through the cut starting the gap of its nonzero read. Work in the
eastward frame. Clocks a and b are the pre-entry clocks. -/
namespace TurmiteLean.Highways.Radius
open Memory

abbrev columnAt (w : Word) (s : State) (t : Nat) := (pos w s t).1

def LongUse (w : Word) (s : State) (x : Int) (j : Nat) : Prop :=
  columnAt w s j = x ∧ old w s j ≠ 0 ∧
  ∃ (i : Nat) (m k : Int), i < j ∧ pos w s i = pos w s j ∧
    (∀ t, i<t → t<j → pos w s t ≠ pos w s j) ∧
    TripFloor (columnAt w s) i j m ∧ FutureFloor (columnAt w s) j k ∧
    x-m ≤ 7 ∧ m+5 ≤ k

variable {w : Word} {s : State} {a b c j v N : Nat} {x : Int}

theorem shared_interval (left : FinalCross w s .east (x-4) a)
    (right : FinalCross w s .east (x-2) b) (use : LongUse w s x j) :
    b < j ∧ Reused w s (a+1) (pos w s j) ∧
      ∀ u, a<u → u<j → pos w s u ≠ pos w s j := by
  obtain ⟨e,non,i,m,k,lt,_,skip,trip,fut,lo,wide⟩ := use
  have kx := fut.1 j (by omega)
  have before : i ≤ a := by
    obtain ⟨t,l,_,z⟩ := trip.2
    apply Nat.le_of_not_gt
    intro bad
    have ge : x-4 ≤ columnAt w s t := left.stays t (by omega)
    omega
  have after : b<j := by
    apply Nat.lt_of_not_ge
    intro bad
    have here : columnAt w s b = x-2-1 := right.nearSide
    have := fut.1 b bad
    omega
  have ab := left.ordered right (by omega)
  have eq := untouched (w:=w) (s:=s) (z:=pos w s j) (a:=a+1) (b:=j)
    (by omega) (fun t l h => skip t (by omega) h)
  refine ⟨after,⟨?_,j,by omega,rfl⟩,fun u l h => skip u (by omega) h⟩
  rw [←eq]
  exact non

/-- A common intervening peak gives two adjacent forbidden rows. -/
theorem vertical_pair (left : FinalCross w s .east (x-4) a)
    (peak : a < v ∧ v < b ∧ x+3 ≤ columnAt w s v) :
    ∃ u, a < u ∧ u+1 ≤ b ∧ columnAt w s u = x ∧ columnAt w s (u+1)=x ∧
      ((pos w s u).2+1 = (pos w s (u+1)).2 ∨
       (pos w s (u+1)).2+1 = (pos w s u).2) := by
  have here : columnAt w s a = x-4-1 := left.nearSide
  obtain ⟨l,h,reach⟩ := peak
  obtain ⟨_|u,⟨lo,hi⟩,first⟩ := exists_least_nat
    (fun t => a ≤ t ∧ x ≤ columnAt w s t) ⟨v,by omega,by omega⟩
  · have : a=0 := by omega
    subst a
    omega
  have au : a < u+1 := by
    by_cases e : a=u+1
    · rw [e] at here
      omega
    omega
  have le : u+1 ≤ v := Nat.le_of_not_gt (fun e => first v e ⟨by omega,by omega⟩)
  have before : columnAt w s u < x := Int.lt_of_not_ge (fun k =>
    first u (by omega) ⟨by omega,k⟩)
  have step : columnAt w s (u+1)=x ∧ dir w s (u+1)=.east := by
    unfold columnAt at hi before ⊢
    rw [next_pos] at hi ⊢
    cases t : dir w s (u+1) <;> rw [t] at hi <;>
      simp [neighbour] at hi ⊢ <;> omega
  refine ⟨u+1,au,by omega,step.1,?_⟩
  unfold columnAt at *
  rw [next_pos w s (u+1),next_dir,step.2]
  cases letter w (old w s (u+1)) <;> simp [Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour,step.1] <;> omega

/-- For the long links at this column, the two visited rows cannot
be used, and both rows must be within seven of every target. -/
theorem row_limits (q : Quiet w s 7 N) (lo : N ≤ a)
    (left : FinalCross w s .east (x-4) a)
    (right : FinalCross w s .east (x-2) b)
    (use : LongUse w s x j) {u : Nat} (l : a < u) (h : u ≤ b)
    (same : columnAt w s u = x) :
    (pos w s u).2 ≠ (pos w s j).2 ∧
    ((pos w s u).2 - (pos w s j).2).natAbs ≤ 7 := by
  obtain ⟨lt,_,skip⟩ := shared_interval left right use
  have e := q u j (by omega) (by omega) use.2.1 (fun t h r => skip t (by omega) r)
  refine ⟨fun eq => skip u l (by omega) (Prod.ext (same.trans use.1.symm) eq),?_⟩
  unfold gap at e
  omega

def compressRow (p y : Int) := if y < p then y else y-2

theorem compress_inj {p y z : Int} (dy : p-6 ≤ y ∧ y ≤ p+7 ∧ y≠p ∧ y≠p+1)
    (dz : p-6 ≤ z ∧ z ≤ p+7 ∧ z≠p ∧ z≠p+1) (dist : (y-z).natAbs ≤ 7)
    (eq : (compressRow p y % 6).toNat = (compressRow p z % 6).toNat) :
    y=z := by
  unfold compressRow at eq
  split at eq <;> split at eq <;> omega

private theorem at_most_six {xs : List Nat} (nd : xs.Nodup)
    (f : Nat → Nat) (lt : ∀ j ∈ xs, f j < 6)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i=j) : xs.length ≤ 6 := by
  have good : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons,List.nodup_cons]
      rw [List.nodup_cons] at nd
      constructor
      · intro h
        obtain ⟨z,m,e⟩ := List.mem_map.mp h
        have := inj z (by simp [m]) y (by simp) e
        exact nd.1 (this ▸ m)
      · exact ih nd.2 (fun j hj => lt j (by simp [hj]))
          (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))
  have sub : xs.map f ⊆ List.range 6 := by
    intro t mem
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (lt _ m)
  simpa using good.length_le_of_subset sub

/-- For one column, no list of distinct long reads can exceed six.
The peak premise comes from the six-column support test two levels
ahead. It need only be witnessed somewhere in the shared interval. -/
theorem six_long (q : Quiet w s 7 N) (lo : N ≤ a)
    (left : FinalCross w s .east (x-4) a)
    (right : FinalCross w s .east (x-2) b)
    (peak : a<v ∧ v<b ∧ x+3 ≤ columnAt w s v)
    (xs : List Nat) (nd : xs.Nodup) (long : ∀ j ∈ xs, LongUse w s x j) :
    xs.length ≤ 6 := by
  obtain ⟨u,l,h,e,f,adj⟩ := vertical_pair left peak
  let p := min (pos w s u).2 (pos w s (u+1)).2
  have bounds (i : Nat) (hi : i ∈ xs) :
      p-6 ≤ (pos w s i).2 ∧ (pos w s i).2 ≤ p+7 ∧
      (pos w s i).2 ≠ p ∧ (pos w s i).2 ≠ p+1 := by
    have r := row_limits q lo left right (long i hi) l (by omega) e
    have t := row_limits q lo left right (long i hi) (by omega) h f
    unfold p
    omega
  refine at_most_six nd (fun i => (compressRow p (pos w s i).2 % 6).toNat)
    (fun _ _ => by omega) ?_
  intro i hi j hj eq
  have ai := long i hi
  have aj := long j hj
  obtain ⟨bi,ri,si⟩ := shared_interval left right ai
  obtain ⟨bj,rj,sj⟩ := shared_interval left right aj
  have d := reuse_pair q (by omega) ri rj
  unfold gap at d
  have same : pos w s i = pos w s j := Prod.ext (ai.1.trans aj.1.symm)
    (compress_inj (bounds i hi) (bounds j hj) (by omega) eq)
  by_cases m : i<j
  · exact False.elim (sj i (by omega) m same)
  by_cases m' : j<i
  · exact False.elim (si j (by omega) m' same.symm)
  omega

/-- Two previous entrances and a deep active site suffice to force
the shared peak. -/
theorem six_long_from_reuse (q : Quiet w s 7 N) (lo : N ≤ a)
    (left : FinalCross w s .east (x-4) a)
    (mid : FinalCross w s .east (x-3) c)
    (right : FinalCross w s .east (x-2) b)
    (deep : ∃ z, Reused w s (b+1) z ∧ x+3 ≤ z.1)
    (xs : List Nat) (nd : xs.Nodup) (long : ∀ j ∈ xs, LongUse w s x j) :
    xs.length ≤ 6 := by
  obtain ⟨z,r,h⟩ := deep
  have ac := left.ordered mid (by omega)
  have cb := mid.ordered right (by omega)
  have s₁ : FinalCross w s .east (x-2-2) a := by
    rw [show x-2-2=x-4 by omega];exact left
  have s₂ : FinalCross w s .east (x-2-1) c := by
    rw [show x-2-1=x-3 by omega];exact mid
  rcases two_intervals q lo s₁ s₂ right (by decide) r (by simp only [axis]; omega)
    with ⟨t,l,u,atT,_⟩|⟨t,l,u,atT,_⟩
  all_goals
    simp only [axis] at atT
    exact six_long (v:=t) q lo left right
      ⟨by omega,by omega,by unfold columnAt;omega⟩ xs nd long

theorem short_rate {D U L S : Nat} (count : U = L+S) (rate : 92*D ≤ 13*U)
    (long : L ≤ 6*D) : 14*D ≤ 13*S ∧ 7*U ≤ 46*S := by
  omega

end TurmiteLean.Highways.Radius
