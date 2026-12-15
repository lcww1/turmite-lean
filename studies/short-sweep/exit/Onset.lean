import Entrance

/-!
# Exact translation onsets over all positive periods

A valid period that started earlier would move both endpoints of a failed
comparison into the matching tail. This argument also excludes multiples.
-/
namespace TurmiteLean.Highways.Reserve.Early

def PosAfter (s p : Nat) (d : Cell) : Prop :=
  ∀ t,s≤t → (orbit word (t+p)).cell =
    ((orbit word t).cell.1+d.1,(orbit word t).cell.2+d.2)

def FaceAfter (s p : Nat) : Prop :=
  ∀ t,s≤t → (orbit word (t+p)).heading=(orbit word t).heading

def ReadAfter (s p : Nat) : Prop :=
  ∀ t,s≤t → (orbit word (t+p)).read=(orbit word t).read

variable {T : Nat} (hit : Gate (orbit word T))
include hit

theorem event (t : Nat) (h : T+2≤t) :
    (orbit word (t+1580)).observe=move 1 (orbit word t).observe := by
  have eq:=(highway hit).1 (t-(T+2))
  dsimp only at eq
  rwa [←Nat.add_assoc (T+2) _ 1580,Nat.add_sub_of_le h] at eq

theorem faces : FaceAfter (T+2) 1580 :=
  fun t ht => by simpa only [move,State.observe] using congrArg Reading.heading (event hit t ht)

theorem reads : ReadAfter (T+2) 1580 :=
  fun t ht => by simpa only [move,State.observe] using congrArg Reading.symbol (event hit t ht)

theorem late0 : (orbit word (T+1580)).observe=⟨(1713,-13744),.east,0⟩ :=
  before1578 (arrival hit)

theorem late1 : (orbit word (T+1+1580)).observe=⟨(1713,-13743),.north,1⟩ :=
  before1579 (arrival hit)

theorem path : PosAfter (T+1) 1580 (8,-8) := by
  intro t ht
  by_cases h : t=T+1
  · subst t
    have here : (orbit word (T+1)).cell=(1705,-13735) := congrArg Reading.cell hit.second_read
    have there : (orbit word (T+1+1580)).cell=(1713,-13743) := by simpa only [State.observe] using congrArg Reading.cell (late1 hit)
    rw [here,there]
    rfl
  · have loc:=congrArg Reading.cell (event hit t (by omega))
    simpa [State.observe,move,shift,Int.sub_eq_add_neg] using loc

theorem path_lower {s p : Nat} {d : Cell} (pos : 0<p) (h : PosAfter s p d) :
    T+1≤s := by
  apply Classical.byContradiction
  intro bad
  have lhs:=congrArg Prod.snd (h T (by omega))
  have rhs:=congrArg Prod.snd (h (T+1580) (by omega))
  have eq:=congrArg Prod.snd (path hit (T+p) (by omega))
  rw [show T+p+1580=T+1580+p by omega] at eq
  have prev : (orbit word (T+1580)).cell=(1713,-13744) :=
    by simpa only [State.observe] using congrArg Reading.cell (late0 hit)
  simp only [prev,hit.site] at lhs rhs eq
  omega

theorem face_lower {s p : Nat} (pos : 0<p) (h : FaceAfter s p) : T+2≤s := by
  apply Classical.byContradiction
  intro bad
  have lhs:=h (T+1) (by omega)
  have rhs:=h (T+1+1580) (by omega)
  have eq:=faces hit (T+1+p) (by omega)
  rw [show T+1+p+1580=T+1+1580+p by omega,rhs,lhs] at eq
  have here : (orbit word (T+1)).heading=.south := congrArg Reading.heading hit.second_read
  have there : (orbit word (T+1+1580)).heading=.north := by simpa only [State.observe] using congrArg Reading.heading (late1 hit)
  rw [here,there] at eq
  contradiction

theorem read_lower {s p : Nat} (pos : 0<p) (h : ReadAfter s p) : T+2≤s := by
  apply Classical.byContradiction
  intro bad
  have lhs:=h (T+1) (by omega)
  have rhs:=h (T+1+1580) (by omega)
  have eq:=reads hit (T+1+p) (by omega)
  rw [show T+1+p+1580=T+1+1580+p by omega,rhs,lhs] at eq
  have here : (orbit word (T+1)).read=3 := congrArg Reading.symbol hit.second_read
  have there : (orbit word (T+1+1580)).read=1 := by simpa only [State.observe] using congrArg Reading.symbol (late1 hit)
  rw [here,there] at eq
  contradiction

theorem path_onset (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d) ↔ T+1≤s := by
  constructor
  · rintro ⟨p,d,pos,h⟩
    exact path_lower hit pos h
  · intro h
    exact ⟨1580,(8,-8),by decide,fun t ht => path hit t (by omega)⟩

theorem pose_onset (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d ∧ FaceAfter s p) ↔ T+2≤s := by
  constructor
  · rintro ⟨p,d,pos,_,h⟩
    exact face_lower hit pos h
  · intro h
    exact ⟨1580,(8,-8),by decide,fun t ht => path hit t (by omega),
      fun t ht => faces hit t (by omega)⟩

theorem full_onset (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d ∧ FaceAfter s p ∧ ReadAfter s p) ↔ T+2≤s := by
  constructor
  · rintro ⟨p,d,pos,_,_,h⟩
    exact read_lower hit pos h
  · intro h
    exact ⟨1580,(8,-8),by decide,fun t ht => path hit t (by omega),
      fun t ht => faces hit t (by omega),fun t ht => reads hit t (by omega)⟩

theorem multiples {s p : Nat} {d : Cell} (pos : 0<p) (h : PosAfter s p d) :
    1580≤p ∧ 1580∣p ∧ 1580*d.1=8*p := by
  have rep : XPeriod (fun i => (orbit word (T+2+i)).cell.1) s p d.1 := by
    intro i hi
    dsimp only
    rw [←Nat.add_assoc (T+2) _ p,h (T+2+i) (by omega)]
  have ok := (highway hit).2.1 s p d.1 rep
  exact ⟨Nat.le_of_dvd pos ok.1,ok⟩

theorem vector {s p : Nat} {d : Cell} (pos : 0<p) (h : PosAfter s p d) :
    ∃ k : Nat,0<k ∧ p=1580*k ∧ d=(8*(k:Int), -8*(k:Int)) := by
  obtain ⟨_,dvd,xval⟩ := multiples hit pos h
  let y := fun i => -(orbit word (T+2+i)).cell.2
  have ystep : ∀ i,y (i+1580)=y i+8 := by
    intro i
    unfold y
    rw [←Nat.add_assoc (T+2) i 1580,path hit (T+2+i) (by omega)]
    dsimp
    omega
  have per : XPeriod y s p (-d.2) := by
    intro i hi
    unfold y
    rw [←Nat.add_assoc (T+2) i p,h (T+2+i) (by omega)]
    dsimp
    omega
  have yval:=drift ystep per
  obtain ⟨k,e⟩:=dvd
  exact ⟨k,by omega,e,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩

end TurmiteLean.Highways.Reserve.Early
#print axioms TurmiteLean.Highways.Reserve.Early.vector
#print axioms TurmiteLean.Highways.Reserve.Early.path_onset
#print axioms TurmiteLean.Highways.Reserve.Early.pose_onset
#print axioms TurmiteLean.Highways.Reserve.Early.full_onset
#print axioms TurmiteLean.Highways.Reserve.Early.multiples
