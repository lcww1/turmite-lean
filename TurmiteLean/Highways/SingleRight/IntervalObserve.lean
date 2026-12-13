import TurmiteLean.Highways.SingleRight.PairSound
import TurmiteLean.Highways.SingleRight.Observe

/-! A single checked interval. The protected region points south-east.
The interpolation argument verifies distances before converting to colours. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval.Block250

open Compression

def frame : Frame := ⟨(266,-260),.east⟩
def clock (j : Nat) := 876211556+3505556*j
def shape (j : Nat) : Split (248+j) :=
  ⟨248+j,0,241+j,0,246+j,3,by omega,by omega,by omega⟩
def weight (j : Nat) : Weights := ⟨22-j,j,by omega⟩
def target (j : Nat) (p : Cell) : Nat :=
  distance (248+j) ((seed (shape j)).symbols p)

theorem bounds {j : Nat} (le : j ≤ 22) : Range (weight j) 248 270 (248+j) := by
  refine ⟨by decide,by decide,by omega,?_⟩
  simp only [Mix,weight,show 22-j+j=22 by omega]
  omega

theorem times {j : Nat} (le : j ≤ 22) : Mix (weight j) (clock 0) (clock 22) (clock j) := by
  simp only [Mix,weight,clock,show 22-j+j=22 by omega]
  omega

set_option maxHeartbeats 4000000 in
private theorem checkPatch :
    ∀ j ∈ List.range 23, ∀ p ∈ patch,
      22*target j p = (22-j)*target 0 p + j*target 22 p := by decide +kernel

theorem targets {j : Nat} (le : j ≤ 22) (p : Cell) :
    Mix (weight j) (target 0 p) (target 22 p) (target j p) := by
  by_cases mem : p ∈ patch
  · simp only [Mix,weight,show 22-j+j=22 by omega]
    exact checkPatch j (List.mem_range.mpr (by omega)) p mem
  have e (i : Nat) : target i p = 248+i := by simp [target,seed,mem,distance]
  rw [e,e,e]
  exact (bounds le).line

def sample (j : Nat) (z : Grid) : Bool :=
  let s := decode (248+j) 208 z
  let ref := seed (shape j)
  decide (z.clock = clock j ∧ s.cell = frame.place ref.cell ∧ s.heading = frame.dir ref.heading) &&
  longEnough z frame 12 && (strip 12).all (fun p =>
    decide (Front p → s.symbols (frame.place p) = ref.symbols p))

theorem sampled {j : Nat} {z : Grid} (ok : sample j z = true) :
    z.clock = clock j ∧ Entry (shape j) frame (decode (248+j) 208 z) := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨t,p,h⟩,len⟩,all⟩ := ok
  refine ⟨t,p,h,?_⟩
  intro a ha
  by_cases mem : a ∈ strip 12
  · exact all a mem ha
  have b : band a := by unfold band; unfold Front at ha; omega
  have short : ∀ x ∈ patch, x.1 ≤ 12 := by decide
  have out : a ∉ patch := fun e => mem (inside_strip b (short _ e))
  rw [(legal (shape j)).2 _ out]
  exact beyond b len mem _ _

theorem measured {j : Nat} {z : Grid} (e : Entry (shape j) frame (decode (248+j) 208 z))
    (v : Valid (248+j) 208 z) (p : Cell) (hp : Front p) :
    dist (248+j) 208 z (frame.place p) = target j p := by
  rw [target,← e.tape _ hp]
  exact (invert (v _)).symm

def accept (s : Pair) :=
  let t := stop 248 270 s
  t.agree && t.lo.ok && t.hi.ok && sample 0 t.lo && sample 22 t.hi

theorem confirm {s : Pair} (cert : many 248 270 3433600 (origin 208) = s)
    (ok : accept s = true) (j : Nat) (le : j ≤ 22) :
    Highway (fun i => orbit (word (248+j)) (clock j+i)) (56*(250+j)-52) (2,-2) := by
  simp only [accept,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨guard,lo⟩,hi⟩,l⟩,r⟩ := ok
  obtain ⟨a,b,z,c,g⟩ := replay (bounds le) cert ⟨guard,lo,hi⟩
  obtain ⟨ta,ea⟩ := sampled l
  obtain ⟨tb,eb⟩ := sampled r
  have tm := g.time
  rw [ta,tb] at tm
  have time := tm.unique (times le)
  have entry : Entry (shape j) frame (decode (248+j) 208 z) := by
    constructor
    · change corner z 208 z.h = _
      rw [← g.right.head,← g.right.corner_eq]
      exact ea.cell
    · exact g.right.head.symm.trans ea.heading
    · intro p hp
      have u := g.cells (frame.place p)
      have da := measured ea a.valid p hp
      have db := measured eb b.valid p hp
      change dist 248 208 _ _ = _ at da
      change dist 270 208 _ _ = _ at db
      rw [da,db] at u
      change colour (248+j) (dist (248+j) 208 z (frame.place p)) = _
      rw [u.unique (targets le p),target]
      have v := (legal (shape j)).1 p
      rw [word_length] at v
      exact invert' v
  have ne : shape j ≠ (shape j).flip := by
    intro e
    have : 248+j = 0 := congrArg Split.a e
    omega
  rw [orbit_tail,← time,c.orbit_eq,show 250+j = 248+j+2 by omega]
  exact least_period entry ne

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval.Block250
