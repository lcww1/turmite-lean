import Corners
namespace TurmiteLean.Highways.Islands.Edge
open Memory
open StripGeometry (Plan span)
open StripMotion (Checked Certificate Duration Aligned)

structure Lap where
  p : Plan
  unit : p.step=1
  m : Nat
  start : Nat
  se : Nat
  ne : Nat
  nw : Nat
  sw : Nat

namespace Lap
variable (f : Lap)
def t1 := f.start + f.se
def t2 := f.t1 + 4
def t3 := f.t2 + f.ne
def half := f.t3 + 4
def t5 := f.half + f.nw
def t6 := f.t5 + 4
def t7 := f.t6 + f.sw
def t8 := f.t7 + 4
def stop := f.t8 + 2

def Leg (q : StripMotion.Section) (t n : Nat) :=
  (∀ i, i<n → q.Foot f.p (Z (t+i))) ∧ q.Join f.p (head t) (head (t+n))

/-- Finite data only. For each departure of one circuit check its outward
images as far as the outside edge of the band. -/
structure Evidence : Prop where
  past : ∀ i, i<f.start → ¬f.p.Exterior f.m (Z i)
  band : ∀ i, f.start≤i → i<f.stop →
    f.p.Exterior 0 (Z i) ∧ ¬f.p.Exterior f.m (Z i)
  copies : ∀ i, f.start≤i → i<f.stop → ∀ k : Nat, k<f.m →
    ∀ z, f.p.Expand k (Z i) z → ¬ f.p.Exterior f.m z →
    ∀ q, f.p.Expand 1 z q → tape f.stop q = tape f.start z
  pose : head f.stop = (head f.start).shift (SE.shift f.p 1 1)
  first : f.Leg (.fixed SE) f.start f.se
  east : f.Leg (.vertical true true) f.t1 4
  second : f.Leg (.fixed ⟨true,true⟩) f.t2 f.ne
  north : f.Leg (.horizontal true false) f.t3 4
  third : f.Leg (.fixed NW) f.half f.nw
  west : f.Leg (.vertical false false) f.t5 4
  fourth : f.Leg (.fixed ⟨false,false⟩) f.t6 f.sw
  south : f.Leg (.horizontal false true) f.t7 4
  last : f.Leg (.fixed SE) f.t8 2

def Need (z : Cell) : Prop :=
  ¬f.p.Exterior f.m z ∧ ∃ i, f.start≤i ∧ i<f.stop ∧ ∃ k, f.p.Expand k (Z i) z

variable {f}
theorem compose_last {p : Plan} {z u v : Cell} {k : Nat}
    (h : p.Exterior 0 z) (d : p.Expand k z u) (go : p.Expand 1 u v) :
    p.Expand (k+1) z v := by
  induction k generalizing z with
  | zero =>
    have eq : u=z := Prod.ext (StripGeometry.axis_zero.mp d.1) (StripGeometry.axis_zero.mp d.2)
    rwa [←eq]
  | succ k ih =>
    obtain ⟨q,left,right⟩ := (p.compose h).mp d
    have out := (p.outward_one (m:=0) (by omega) left).mp h
    have pos := p.pos
    have next : p.Exterior 0 q := by unfold Plan.Exterior at out ⊢;omega
    exact (p.compose h).mpr ⟨q,left,ih next right⟩

variable (e : f.Evidence)
include e

theorem fresh (z : Cell) (far : f.p.Exterior f.m z) : tape f.start z=0 ∧ tape f.stop z=0 := by
  have miss (i : Nat) (lt : i<f.stop) : Z i ≠ z := by
    rintro rfl
    by_cases h : i<f.start
    · exact e.past i h far
    · exact (e.band i (by omega) lt).2 far
  have free (t : Nat) (le : t≤f.stop) : tape t z=0 := by
    change ink rule blank t z=0
    rw [untouched (Nat.zero_le t) (fun i _ hi => miss i (by omega))]
    rfl
  exact ⟨free _ (by unfold stop t8 t7 t6 t5 half t3 t2 t1;omega),free _ (Nat.le_refl _)⟩

theorem outward_depth {i k : Nat} {z : Cell} (lo : f.start≤i) (hi : i<f.stop)
    (d : f.p.Expand k (Z i) z) : f.p.Exterior k z := by
  have out := (e.band i lo hi).1
  simpa only [span,f.unit,Int.mul_one,Int.zero_add] using
    (f.p.outward (m:=0) (by omega) out d).mp out

theorem outside (z : Cell) (h : f.Need z) : f.p.Exterior 0 z := by
  obtain ⟨_,i,lo,hi,k,d⟩ := h
  have := outward_depth e lo hi d
  unfold Plan.Exterior at *
  omega

theorem closed (z : Cell) (h : f.Need z) (q : Cell) (go : f.p.Expand 1 z q) :
    (f.Need q ∨ f.p.Exterior f.m q) ∧
    (tape f.stop q=tape f.start z) := by
  obtain ⟨inside,i,lo,hi,k,d⟩ := h
  have depth := outward_depth e lo hi d
  have lt : k<f.m := by unfold Plan.Exterior at inside depth;omega
  refine ⟨?_,e.copies i lo hi k lt z d inside q go⟩
  by_cases away : f.p.Exterior f.m q
  · exact Or.inr away
  left
  refine ⟨away,i,lo,hi,k+1,?_⟩
  -- To compose on the right, use the expansion transport with one extra stage.
  have a := (e.band i lo hi).1
  exact compose_last a d go

theorem inMask {i : Nat} (l : f.start≤i) (h : i<f.stop) : f.Need (Z i) := by
  refine ⟨(e.band i l h).2,i,l,h,0,?_⟩
  exact ⟨StripGeometry.axis_zero.mpr rfl,StripGeometry.axis_zero.mpr rfl⟩

theorem validLeg {q : StripMotion.Section} {t n : Nat} (h : f.Leg q t n)
    (lo : f.start≤t) (hi : t+n≤f.stop) :
    Checked f.p f.Need move q.first (state t) q.last (state (t+n))
      (fun a b => (q.extra a b+1)*n) := by
  have j := h.2
  unfold head at j
  rw [time_add] at j ⊢
  refine Checked.leg q (state t) n (fun z => ∃ i, i<n ∧ Z (t+i) = z) ?_ ?_ ?_ j
  · rintro _ ⟨i,lt,rfl⟩;exact inMask e (by omega) (by omega)
  · rintro _ ⟨i,lt,rfl⟩;exact h.1 i lt
  · intro i lt
    exact ⟨i,lt,by rw [←time_add];rfl⟩

end Lap
end TurmiteLean.Highways.Islands.Edge
