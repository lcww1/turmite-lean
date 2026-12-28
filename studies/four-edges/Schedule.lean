import EdgeStudy

namespace StripMotion.Checked
open StripGeometry
variable {p : StripGeometry.Plan} {P : Cell → Prop} {σ : Type} {w : Rule σ}
  {c d : Corner} {s t : State σ} {D : Duration}

theorem baseTime (h : Checked p P w c s d t D) : run w s (D 0 0)=t := by
  induction h with
  | leg q s n A sub foot pass join =>
    cases q <;> simp [Section.extra]
  | seq front back ih ij => rw [run_add,ih,ij]

/-- Restrict the transported image to cells actually visited during a prefix. -/
theorem focus (h : Checked p P w c s d t D) {Q : Cell → Prop}
    (within : Within w Q s (D 0 0)) : Checked p (fun z => P z ∧ Q z) w c s d t D := by
  induction h with
  | leg q s n A sub foot pass join =>
    have wq : Within w Q s n := by cases q <;> simpa [Section.extra] using within
    exact Checked.leg q s n (fun z => A z ∧ Q z)
      (fun z hz => ⟨sub z hz.1,hz.2⟩) (fun z hz => foot z hz.1)
      (fun i hi => ⟨pass i hi,wq i hi⟩) join
  | @seq c d e s t u i j front back ih ij =>
    change Within w Q s (i 0 0+j 0 0) at within
    refine (ih fun k hk => within k (by omega)).seq (ij ?_)
    intro k hk
    have v := within (i 0 0+k) (by omega)
    rw [run_add,front.baseTime] at v
    exact v

end StripMotion.Checked

namespace TurmiteLean.Highways.Islands.Edge.Lap
open StripMotion (Checked Aligned Duration Corner)
variable {f : Lap} {n t : Nat} {c : StripMotion.Corner} {D : Duration}

/-- Measured first attainment of the extreme level in the finite reference lap.
The previous level was attained before the lap began. -/
structure Peak (h : Side) (a t b : Nat) (r : Int) : Prop where
  prior : ∃ i, i<a ∧ level h (Z i)=r-1
  first : ∀ i, i<t → level h (Z i)<r
  atTime : level h (Z t)=r
  bound : ∀ i, i<b → level h (Z i)≤r

theorem spread {x y l : Int} (g : StripGeometry.Axis 1 l n x y) :
    x-n≤y ∧ y≤x+n := by
  simp only [StripGeometry.Axis,StripGeometry.span,Int.mul_one] at g
  rcases g with a|b|⟨_,_,i,hi,eq⟩ <;> omega

theorem upper {x y : Cell} (h : Side) (go : f.p.Stretch n n x y) :
    level h y ≤ level h x+n := by
  obtain ⟨a,b⟩ := go
  rw [f.unit] at a b
  have := spread a
  have := spread b
  cases h <;> simp [level,view] <;> omega

def Face (h : Side) (c : StripMotion.Corner) : Prop :=
  match h with
  | .east => c.east=true
  | .west => c.east=false
  | .north => c.north=true
  | .south => c.north=false

variable (e : f.Evidence)
include e
theorem through {h : Side} {r : Int}
    (q : Checked f.p f.Need move SE (state f.start) c (state t) D)
    (limit : ∀ i, i<D 0 0 → level h (Z (f.start+i)) ≤ r)
    (j : Nat) {k : Nat} (lo : f.clock j≤k) (hi : k<f.clock j+D j j) :
    level h (Z k) ≤ r+j := by
  have a := q.focus (Q:=fun z => level h z≤r) (by
    intro i hi
    rw [←time_add]
    exact limit i hi)
  have s := (stage e j).1
  have down : Aligned f.p (fun z => f.Need z ∧ level h z≤r) j j SE
      (state f.start) (state (f.clock j)) :=
    ⟨s.1,fun z hz => s.2 z hz.1⟩
  have g := (a.transport (fun z hz => outside e z hz.1) down).2 (k-f.clock j) (by omega)
  rw [←time_add,Nat.add_sub_of_le lo] at g
  obtain ⟨z,⟨_,small⟩,go⟩ := g
  exact Int.le_trans (upper (f:=f) h go) (Int.add_le_add_right small _)

theorem full_limit {h : Side} {r : Int} (limit : ∀ i, i<f.stop → level h (Z i)≤r)
    (j : Nat) {k : Nat} (lo : f.clock j≤k) (hi : k<f.clock (j+1)) :
    level h (Z k) ≤ r+j := by
  have a := (outwardRun e).seq (homeRun e)
  rw [tick] at hi
  refine through e a ?_ j lo hi
  intro i hi
  apply limit
  unfold outwardTime homeTime at hi
  unfold stop t8 t7 t6 t5 half t3 t2 t1
  omega

theorem before_limit {h : Side} {r : Int} (limit : ∀ i, i<f.stop → level h (Z i)≤r)
    {t : Nat} (early : ∀ i, i<t → level h (Z i)<r) (lt : f.start≤t)
    (j : Nat) {k : Nat} (hi : k<f.clock j) : level h (Z k)<r+j := by
  induction j with
  | zero =>
    simp [clock] at hi
    simpa using early k (by omega)
  | succ j ih =>
    by_cases b : k<f.clock j
    · have := ih b;omega
    have := full_limit e limit j (k:=k) (by omega) hi
    omega

/-- An exact formula for the unique strict record in every lap. -/
theorem record_law {h : Side} {r : Int} (face : Face h c)
    (observed : Peak h f.start t f.stop r) (base : f.start+D 0 0=t)
    (q : Checked f.p f.Need move SE (state f.start) c (state t) D)
    (inside : ∀ j, f.clock j + D j j < f.clock (j+1)) (j : Nat) :
    let u := f.clock j+D j j
    level h (Z u)=r+j ∧ RecordAt h u ∧
      ∀ i, f.clock j≤i → i<f.clock (j+1) → RecordAt h i → i=u := by
  let u := f.clock j+D j j
  have allValues (j : Nat) : level h (Z (f.clock j+D j j))=r+j := by
    have b := (q.transport (outside e) (stage e j).1).1.1
    rw [←time_add] at b
    have eq : Z (f.clock j+D j j) = StripMotion.add (Z t) (c.shift f.p j j) := congrArg StripMotion.Pose.loc b
    rw [eq,←observed.atTime]
    cases h <;> simp [Face] at face <;>
      simp [level,view,StripMotion.add,StripMotion.Corner.shift,StripMotion.signed,StripGeometry.span,f.unit,face] <;> omega
  have value : level h (Z u)=r+j := allValues j
  have recAt : RecordAt h u := by
    intro k hi
    rw [value]
    by_cases b : k<f.clock j
    · exact before_limit e observed.bound observed.first (by omega) j b
    have upper_bound : ∀ i, i<D 0 0 → level h (Z (f.start+i)) ≤ r-1 := by
      intro i l
      have := observed.first (f.start+i) (by omega)
      omega
    have := through e q upper_bound j (k:=k) (by omega) hi
    omega
  refine ⟨value,recAt,?_⟩
  intro i l g recI
  change i=u
  rcases Nat.lt_trichotomy i u with lt|eq|gt
  · have low : ∃ k, k<i ∧ level h (Z k)=r+j-1 := by
      cases j with
      | zero =>
        obtain ⟨k,a,b⟩ := observed.prior
        simp [clock] at l
        exact ⟨k,by omega,by omega⟩
      | succ j =>
        have := inside j
        exact ⟨f.clock j+D j j,by omega,by rw [allValues];omega⟩
    obtain ⟨k,lk,vk⟩ := low
    have := recI k lk
    have := recAt i lt
    omega
  · exact eq
  · have := full_limit e observed.bound j l g
    have := recI u gt
    omega

end TurmiteLean.Highways.Islands.Edge.Lap
