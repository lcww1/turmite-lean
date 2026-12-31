import Corner.Catalogue

/-! A left inverse on the actual legal row generator, including the two-letter
case. The argument only needs north and south rows. -/
namespace TurmiteLean.EvenDilation.Corner.Recovery
open TurmiteLean.Highways

structure Sig where
  i : Nat
  j : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def north (w : Nat → Rotor) (p q : Nat) : Option Sig :=
  if p%2 = 0 then
    if q%2 = 0 then none else some ⟨(p-2)/2,(q-1)/2,2,1⟩
  else if q%2 = 1 then some ⟨(p-1)/2,(q-1)/2,1,1⟩
  else if w (p/2) = .right then some ⟨(p-1)/2,(q-2)/2,1,2⟩
  else some ⟨(p-1)/2,q/2,1,0⟩

def decode (w : Nat → Rotor) (n : Nat) (z : Row) : Option Sig :=
  match z.dir with
  | .north => north w z.A z.B
  | .south =>
    if z.A = (z.D+2)%(4*n) ∧ z.B = (z.C+2)%(4*n) ∧ z.C%4 = 0 ∧ z.D%4 = 0
    then some ⟨z.D/2,z.C/2,2,2⟩ else none
  | _ => none

def block (w : Nat → Rotor) (n i j : Nat) (f : Flags) : List Row :=
  let N := fun m => row 2 n i j m f (w i) (w j) .north
  let S := fun m => row 2 n i j m f (w i) (w j) .south
  [N 0,N 1] ++ if f.south (w j) then [S 0,S 1] else []

variable {n i j : Nat} {f : Flags} {w : Nat → Rotor}
theorem bounds (h : legal (w i) (w j) i j f) :
    1 ≤ f.x ∧ f.x ≤ 2 ∧ f.y ≤ 2 ∧
    (f.x = 2 → i%2 = 0 ∧ f.y ≠ 0) ∧
    (f.y = 2 → j%2 = 0) ∧
    (f.x = 1 → f.y = 0 → w i = .left) ∧
    (f.x = 1 → f.y = 2 → w i = .right) ∧
    (f.x = 2 → f.y = 2 → f.south (w j) = true) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> cases s : w i <;> cases t : w j <;>
    simp_all [legal, Flags.x, Flags.y, Flags.south]

theorem recoverFlags (w : Nat → Rotor) {g : Flags}
    (u : legal (w i) (w j) i j f) (v : legal (w i) (w j) i j g)
    (x : f.x = g.x) (y : f.y = g.y) : f = g := by
  have a : f.extra = g.extra := by
    unfold Flags.x at x
    cases h : f.extra <;> cases k : g.extra <;> simp [h,k] at *
  have b : f.east = g.east := by
    cases s : w i
    · exact (u.2.1 s).trans (a.trans (v.2.1 s).symm)
    · exact (u.1 s).trans (v.1 s).symm
  have c : f.west = g.west := by
    unfold Flags.y at y
    cases h : f.west <;> cases k : g.west <;> simp [h,k,b] at *
  cases f;cases g;congr

theorem test {m x : Nat} (hm : m < 4*n) (hx : x ≤ 2) :
    (m+x)%(4*n) = (m+2)%(4*n) ↔ x = 2 := by
  refine ⟨fun h => ?_,by intro e;rw [e]⟩
  rw [Nat.add_comm m, Nat.add_comm m] at h
  have z := cancel_mod (Nat.le_of_lt hm) h
  rw [Nat.mod_eq_of_lt (show x < 4*n by omega),Nat.mod_eq_of_lt (show 2 < 4*n by omega)] at z
  exact z

theorem north_rows (hi : i < 2*n) (hj : j < 2*n) (l : legal (w i) (w j) i j f) :
    decode w n (row 2 n i j 0 f (w i) (w j) .north) = none ∧
    decode w n (row 2 n i j 1 f (w i) (w j) .north) =
      if f.x = 2 ∧ f.y = 2 then none else some ⟨i,j,f.x,f.y⟩ := by
  obtain ⟨x,u,y,a,b,c,d,_⟩ := bounds l
  have p : 2*i+f.x < 4*n := by omega
  have q : 2*j+f.y < 4*n := by omega
  simp only [decode,row,Nat.zero_mul,Nat.add_zero,Nat.one_mul,show 2*2=4 by decide,
    Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt (show 2*i<4*n by omega),
    Nat.mod_eq_of_lt (show 2*j<4*n by omega)]
  constructor
  · simp [north]
  · have A : f.x = 1 ∨ f.x = 2 := by omega
    have B : f.y = 0 ∨ f.y = 1 ∨ f.y = 2 := by omega
    rcases A with a1|a2 <;> rcases B with b0|b1|b2
    · simp only [a1,b0,north,show (2*i+1)/2=i by omega,c a1 b0]
      simp <;> omega
    · simp [a1,b1,north] <;> omega
    · simp only [a1,b2,north,show (2*i+1)/2=i by omega,d a1 b2]
      simp <;> omega
    · omega
    · simp [a2,b1,north] <;> omega
    · simp [a2,b2,north]

theorem south_row (hi : i < 2*n) (hj : j < 2*n) (l : legal (w i) (w j) i j f)
    {m : Nat} (hm : m < 2) :
    decode w n (row 2 n i j m f (w i) (w j) .south) =
      if f.x = 2 ∧ f.y = 2 ∧ m = 0 then some ⟨i,j,2,2⟩ else none := by
  obtain ⟨x,u,y,a,b,_,_,_⟩ := bounds l
  have p : 2*i+m*f.x < 4*n := by
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
  have q : 2*j+m*f.y < 4*n := by
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
  simp only [decode,row,show 2*2=4 by decide,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q,
    test p u,test q y]
  by_cases g : f.x = 2 ∧ f.y = 2
  · obtain ⟨X,Y⟩ := g
    have ax := (a X).1
    have by' := b Y
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · have a0 : (2*i)%4=0 := by omega
      have b0 : (2*j)%4=0 := by omega
      simp [X,Y,a0,b0]
    · have a1 : (2*i+2)%4≠0 := by omega
      simp [X,Y,a1]
  · split <;> split <;> first | rfl | omega

theorem one (hi : i < 2*n) (hj : j < 2*n) (l : legal (w i) (w j) i j f) :
    (block w n i j f).filterMap (decode w n) = [⟨i,j,f.x,f.y⟩] := by
  have hn := north_rows hi hj l
  have hs := south_row hi hj l (m := 0) (by decide)
  have ht := south_row hi hj l (m := 1) (by decide)
  have both := (bounds l).2.2.2.2.2.2.2
  by_cases h : f.x = 2 ∧ f.y = 2
  · have e := both h.1 h.2
    simp [block,e,hn.1,hn.2,hs,ht,h]
  · cases e : f.south (w j) <;> simp [block,e,hn.1,hn.2,hs,ht,h]

/-- The decoder does not use the association between a record and its lap. -/
abbrev Valid (w : Nat → Rotor) (n : Nat) :=
  {p : Nat × Nat × Flags // p.1 < 2*n ∧ p.2.1 < 2*n ∧ legal (w p.1) (w p.2.1) p.1 p.2.1 p.2.2}

def key (p : Valid w n) : Sig := ⟨p.val.1,p.val.2.1,p.val.2.2.x,p.val.2.2.y⟩
def emit (p : Valid w n) := block w n p.val.1 p.val.2.1 p.val.2.2

theorem unordered (H : List (Valid w n)) (rows : List Row)
    (order : rows.Perm (H.flatMap emit)) :
    (rows.filterMap (decode w n)).Perm (H.map key) := by
  apply (order.filterMap _).trans
  suffices (H.flatMap emit).filterMap (decode w n) = H.map key by rw [this]
  clear order
  induction H with
  | nil => rfl
  | cons p t ih =>
    have z : (emit p).filterMap (decode w n) = [key p] :=
      one p.property.1 p.property.2.1 p.property.2.2
    simp only [List.flatMap_cons,List.filterMap_append,z,ih,List.map_cons,List.singleton_append]

/-- Membership alone suffices. H can describe a finite window, an all-time
support, or a catalogue with no assumed dynamical realization. -/
def observed (H : Valid w n → Prop) (r : Row) : Prop :=
  ∃ p, H p ∧ r ∈ emit p

theorem support (H : Valid w n → Prop) (z : Sig) :
    (∃ r, observed H r ∧ decode w n r = some z) ↔ ∃ p, H p ∧ key p = z := by
  have rule (p : Valid w n) :
      (∃ r ∈ emit p, decode w n r = some z) ↔ key p = z := by
    rw [← List.mem_filterMap]
    have e : (emit p).filterMap (decode w n) = [key p] :=
      one p.property.1 p.property.2.1 p.property.2.2
    rw [e,List.mem_singleton,eq_comm]
  constructor
  · rintro ⟨r,⟨p,h,t⟩,a⟩
    exact ⟨p,h,(rule p).mp ⟨r,t,a⟩⟩
  · rintro ⟨p,h,a⟩
    obtain ⟨r,t,b⟩ := (rule p).mpr a
    exact ⟨r,⟨p,h,t⟩,b⟩

theorem key_unique {p q : Valid w n} (e : key p = key q) : p = q := by
  obtain ⟨⟨i,j,f⟩,_,_,hf⟩ := p
  obtain ⟨⟨k,l,g⟩,_,_,hg⟩ := q
  simp only [key,Sig.mk.injEq] at e
  obtain ⟨rfl,rfl,x,y⟩ := e
  have hfg : f = g := recoverFlags w hf hg x y
  subst g
  rfl

theorem covers (H G : Valid w n → Prop) :
    (∀ r, observed H r → observed G r) ↔ ∀ p, H p → G p := by
  constructor
  · intro sub p h
    obtain ⟨r,b,a⟩ := (support H (key p)).mpr ⟨p,h,rfl⟩
    obtain ⟨q,g,e⟩ := (support G (key p)).mp ⟨r,sub r b,a⟩
    exact key_unique e ▸ g
  · rintro sub r ⟨p,h,b⟩
    exact ⟨p,sub p h,b⟩

end TurmiteLean.EvenDilation.Corner.Recovery
