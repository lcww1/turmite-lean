import TurmiteLean.Highways.GrowingStrips.Certificate

namespace TurmiteLean.Highways.GrowingStrips
open PrefixCertificate

private theorem projection (h : Side) (d z : Cell) (k : Nat) :
    (view h (shift d k z)).2=(view h z).2+(k:Int)*(view h d).2 := by
  obtain ⟨x,y⟩ := z; obtain ⟨u,v⟩ := d
  cases h <;> simp [view,shift,Int.mul_neg] <;> omega

/-- Increasing the time between successive records a fixed distance apart
precludes all translated tails. The head may make arbitrary excursions in
the transverse direction. -/
theorem no_highway {c : Case} (v : Verified c) {w : Word} (agree : Agrees c.opening w) :
    ¬ TranslatedTail (fun t => (orbit w t).cell) := by
  obtain ⟨hs,hi,hd⟩ := positive v
  rintro ⟨s,p,hp,d,_,tail⟩
  let F := fun t => (view c.front (orbit w t).cell).2
  let drift := (view c.front d).2
  have phase (k j : Nat) (hj : j<p) : F (s+p*k+j)=F (s+j)+(k:Int)*drift := by
    simpa only [F,drift,projection] using congrArg (fun z => (view c.front z).2) (tail k j hj)
  have splitTime (t : Nat) (ht : s≤t) : s+p*((t-s)/p)+(t-s)%p=t := by
    have h := Nat.mod_add_div (t-s) p; omega
  have later (t k : Nat) (ht : s≤t) : F (t+p*k)=F t+(k:Int)*drift := by
    let i := (t-s)/p
    let j := (t-s)%p
    have hj : j<p := Nat.mod_lt _ hp
    have e : s+p*i+j=t := splitTime t ht
    have comb : s+p*(i+k)+j=t+p*k := by rw [Nat.mul_add]; omega
    have left := phase (i+k) j hj
    have right := phase i j hj
    rw [comb] at left; rw [e] at right
    simp only [Int.natCast_add,Int.add_mul] at left; omega
  have tge (n : Nat) : n≤c.time n := by
    induction n with
    | zero => omega
    | succ n ih => rw [Case.time]; omega
  have lge (n : Nat) : (n:Int)≤c.level n := by
    have e := Nat.le_mul_of_pos_right n hs
    have cast : (n:Int)≤(n:Int)*(c.stride:Int) := by exact_mod_cast e
    unfold Case.level; omega
  have val (n : Nat) : F (c.time n)=c.level n := reaches v agree n
  have pos : 0<drift := by
    apply Classical.byContradiction
    intro neg
    let entries := (List.range p).map (fun j => (F (s+j)).toNat)
    let bound := entries.foldr max 0
    have upper (xs : List Nat) (j : Nat) (hj : j∈xs) : j≤xs.foldr max 0 := by
      induction xs with
      | nil => simp at hj
      | cons x xs ih => rcases List.mem_cons.mp hj with rfl|h
                        · exact Nat.le_max_left ..
                        · exact Nat.le_trans (ih h) (Nat.le_max_right ..)
    let n := s+bound+1
    let t := c.time n
    have ht : s≤t := Nat.le_trans (by dsimp [n]; omega : s≤n) (tge n)
    let i := (t-s)/p
    let j := (t-s)%p
    have hj : j<p := Nat.mod_lt _ hp
    have e : s+p*i+j=t := splitTime t ht
    have marked := phase i j hj
    rw [e,val n] at marked
    have bounded := upper entries (F (s+j)).toNat (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
    change (F (s+j)).toNat≤bound at bounded
    have nonpos := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (show drift≤0 by omega)
    have large := lge n
    have nb : bound<n := by dsimp [n]; omega
    omega
  let n := s+p*c.stride+1
  have ht := tge n
  have enough : s≤n := by dsimp [n]; omega
  have jump := later (c.time n) c.stride (Nat.le_trans enough ht)
  have duration := Nat.le_mul_of_pos_right n hi
  have before : c.time n+p*c.stride < c.time (n+1) := by
    change c.time n+p*c.stride < c.time n+(c.firstDuration+n*c.increment)
    have width : p*c.stride<n := by dsimp [n]; omega
    omega
  have below := first_reach v agree (n+1) _ before
  change F (c.time n+p*c.stride)<c.level (n+1) at below
  have gain : (c.stride:Int)≤(c.stride:Int)*drift := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show (1:Int)≤drift by omega) (Int.natCast_nonneg c.stride)
  rw [jump,val] at below
  simp only [Case.level,Int.natCast_succ,Int.add_mul,Int.one_mul] at below
  omega

end TurmiteLean.Highways.GrowingStrips
